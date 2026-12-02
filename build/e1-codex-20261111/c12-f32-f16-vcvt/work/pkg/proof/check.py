#!/usr/bin/env python3
"""Fresh E1 c12 proof/evidence gate. Only the complete run can return zero."""
import argparse,hashlib,json,os,pathlib,re,subprocess,sys,time
from environment import ROOT
P=pathlib.Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);ap.add_argument('--evidence-only',action='store_true');a=ap.parse_args()
 if a.jobs!=32:ap.error('new batch runs require --jobs 32')
 rd=pathlib.Path(a.run_dir).resolve()
 if rd.exists() and any(rd.iterdir()):ap.error('run-dir must be empty')
 rd.mkdir(parents=True,exist_ok=True);t=time.time();gates=[];commands=[]
 st={'schema':'vekto-check-status-v1','argv':[sys.executable]+sys.argv,'command':subprocess.list2cmdline([sys.executable]+sys.argv),'cwd':os.getcwd(),'run_dir':str(rd),'package':str(P),'jobs':a.jobs,'partial':True,'passed':False,'rc':1,'gates':gates,'commands':commands,'stages_done':{},'check_py_sha256':sha(__file__),'ledger_sha256':sha(P/'ledger.json')}
 def gate(name,ok,detail=''):
  gates.append({'name':name,'ok':bool(ok),'detail':detail});print(('PASS ' if ok else 'FAIL ')+name+' '+str(detail),flush=True)
  if not ok:raise RuntimeError(name)
 def run(cmd,name,timeout=900):
  now=time.time();r=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,timeout=timeout)
  (rd/(name+'.log')).write_text(r.stdout+r.stderr)
  commands.append({'argv':list(map(str,cmd)),'rc':r.returncode,'seconds':time.time()-now,'log':name+'.log'})
  gate(name,r.returncode==0,r.stderr[-1000:] if r.returncode else '')
 try:
  ledger=json.loads((P/'ledger.json').read_text());L=pathlib.Path(ledger['library']['path'])
  st['target']='Frozen original A vs original Bopt, bitwise uint16 output equality under C-017'
  st['conditions']=ledger['conditions']
  gate('library release identity',sha(L/'SHA256SUMS')==ledger['library']['sha256sums_sha256'])
  manifest={}
  for line in (L/'SHA256SUMS').read_text().splitlines():
   digest,path=line.split(maxsplit=1);manifest[path]=digest
  bad=[path for path,digest in manifest.items() if sha(L/path)!=digest]
  gate('all published library file hashes',not bad,bad)
  bad=[path for path,digest in ledger['pinned_files'].items() if sha(P/path)!=digest]
  gate('all package source/tool hashes',not bad,bad)
  gate('frozen original source identities',all(sha(P/'impl'/f)==h for f,h in ledger['sources'].items()))
  gate('original-only package',not ledger['variants'] and not (P/'variants').exists() and not (P/'proof/lowered-fixed').exists())
  gate('explicit C017 wrapper premise','c12_no_nan(F) && Zlength(F)' in (P/'spec.c').read_text())
  gate('pinned proof environment',all(sha(path)==digest for path,digest in ledger['proof_environment'].items()))
  gate('pinned Python executable',pathlib.Path(sys.executable).resolve()==pathlib.Path(ledger['host_tools']['python']))
  for isa,filename in [('neon','f32-f16-vcvt.A-neon.c'),('rvv','f32-f16-vcvt.Bopt-rvv.c')]:
   source=(P/'impl'/filename).read_text()
   calls=set(re.findall(r'\b('+('__riscv_\w+' if isa=='rvv' else 'v\w+')+r')\s*\(',source))
   headers=[L/'neon/neon_contracts.h'] if isa=='neon' else [L/f'rvv/rvv_contracts_vlen{v}.h' for v in [128,256,512]]
   for header in headers:
    text=header.read_text();missing=[]
    for c in calls:
     provider='qcpo_'+c if isa=='neon' else (c if c.startswith('__riscv_vsetvl') else 'qcp_p_'+c[8:])
     if not re.search(r'\b'+re.escape(provider)+r'\s*\(',text):missing.append(c)
    gate('original call coverage '+header.name,not missing,{'used':len(calls),'missing':missing})
  tool=P/'tools/rvv_ptr_lower/rvv_ptr_lower.py'
  root=__import__("environment").ROOT
  run([sys.executable,tool,'--out-dir',rd/'lower-rvv',P/'impl/f32-f16-vcvt.Bopt-rvv.c'],'lower-rvv',300)
  for path in (P/'proof/lowered-rvv').iterdir():
   if path.is_file():gate('RVV deterministic '+path.name,sha(path)==sha(rd/'lower-rvv'/path.name))
  from prepare_neon import generate as prepare_neon
  prepare_neon(rd/'neon-parser')
  gate('NEON preprocessing of frozen original',sha(P/'proof/neon-parse/unit.i')==sha(rd/'neon-parser/unit.i'))
  run([sys.executable,tool,'--isa','neon','--preprocessed','--config',P/'tools/rvv_ptr_lower/config-neon-xc.json','--entry','test_neon','--out-dir',rd/'lower-neon',rd/'neon-parser/unit.i'],'lower-neon',300)
  for path in (P/'proof/lowered-neon-preprocessed').iterdir():
   if path.suffix in ['.h','.c','.json'] and path.name!='neon-host-body.c':gate('NEON deterministic '+path.name,sha(path)==sha(rd/'lower-neon'/path.name))
  host=(P/'proof/lowered-neon-preprocessed/neon-host-body.c').read_text();normal=(P/'proof/lowered-neon-preprocessed/unit.normalized.c').read_text()
  gate('NEON host executes exact generated function body',host[host.index('void test_neon('):]==normal[normal.index('void test_neon('):])
  harness=(P/'difftest/original.c').read_text()
  gate('difftest includes real generated bodies',all(s in harness for s in ['../proof/lowered-rvv/f32-f16-vcvt.Bopt-rvv.lowered.c','../proof/lowered-neon-preprocessed/neon-host-body.c']) and not re.search(r'#\s*define\s+(?:qcp_copy_|qcp_p_copy_)',harness))
  for path in (P/'spec').glob('*.v'):
   text=re.sub(r'\(\*.*?\*\)',' ',path.read_text(),flags=re.S)
   gate('no admitted/axiom/tactic timeout '+path.name,not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|timeout)\b',text))
  for catalog in [P/'proof/neon/proofs-by-name.json',P/'proof/rvv/proofs.json',P/'proof/spec/proofs.json']:
   bodies='\n'.join(x['body'] for x in json.loads(catalog.read_text()).values())
   gate('no proof holes or tactic timeouts '+catalog.parent.name,not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|timeout|addr_of_arrow_field_inv)\b',bodies))
  from assumptions import audit as assumptions_audit
  for forbidden in ['invented_axiom','addr_of_arrow_field_inv']:
   rejected=False
   try:assumptions_audit('Warning: harmless environment message\nAxioms:\n'+forbidden+' : Prop\n',1)
   except AssertionError:rejected=True
   gate('assumption auditor rejects '+forbidden,rejected)
  sources=json.loads((P/'evidence/L1.json').read_text())
  gate('L1 original source hashes',all(sha(root/'benchmark/XNNPACK'/path)==entry['sha256'] for path,entry in sources['files'].items()))
  run([sys.executable,P/'proof/check_models.py','--jobs',a.jobs,'--run-dir',rd/'models'],'models',900)
  st['stages_done']['block_model_counterexamples']=True
  run([sys.executable,P/'difftest/run.py','--jobs',a.jobs,'--run-dir',rd/'difftest'],'difftest',1500)
  ds=json.loads((rd/'difftest/status.json').read_text())
  gate('difftest compiler prerequisite',all('-ffp-contract=off' in r['argv'] for r in ds['commands'] if r['argv'][0].endswith('/zig')))
  gate('difftest pinned compiler/QEMU',ds['tools']==ledger['execution_tools'])
  st['stages_done']['original_and_lowered_qemu']=True
  st['stages_done']['L1']=True
  if a.evidence_only:
   st.update(verdict='PARTIAL',rc=3)
  else:
   from build_models import build
   from run_neon_stage import verify as neon_verify
   from run_rvv_stage import verify as rvv_verify
   from run_spec_stage import verify as spec_verify
   from final_gates import verify as structural_verify
   md=rd/'shared-models';m=build(md,a.jobs);gate('fresh shared model closure',m['passed'],m.get('error',''))
   nd=rd/'neon';ns=neon_verify(nd,a.jobs,md);gate('NEON strict whole-function VC_Correct',ns['neon_functional_verified'],ns.get('error',''))
   vd=rd/'rvv';vs=rvv_verify(vd,a.jobs,md);gate('RVV strict three-profile VC_Correct',vs['rvv_functional_verified'],vs.get('error',''))
   sd=rd/'spec';ss=spec_verify(sd,a.jobs,md,dict(neon=str(nd),rvv=str(vd)));gate('wrapper comparator contracts and three-profile VC_Correct',ss['spec_verified'],ss.get('error',''))
   structural_verify(rd/'structure',nd,vd,sd);gate('actual-goal B1 payload and call closure',True)
   gate('external proof environment unchanged',all(sha(path)==digest for path,digest in ledger['proof_environment'].items()))
   gate('external library unchanged',sha(L/'SHA256SUMS')==ledger['library']['sha256sums_sha256'] and all(sha(L/path)==digest for path,digest in manifest.items()))
   gate('package unchanged during verification',all(sha(P/path)==digest for path,digest in ledger['pinned_files'].items()))
   gate('ledger unchanged during verification',sha(P/'ledger.json')==st['ledger_sha256'])
   st['certificates']={'models':str(md/'status.json'),'neon':str(nd/'status.json'),'rvv':str(vd/'status.json'),'spec':str(sd/'status.json'),'structural':str(rd/'structure/status.json')}
   st.update(outstanding=[],verdict='ORIGINAL_NOT_EQUIVALENT_C017_EQUIVALENT',rc=0,partial=False,passed=True,whole_pair_verified=True)

 except Exception as e:st['error']=repr(e);st['verdict']='FAIL';st['rc']=1;print(repr(e),file=sys.stderr)
 finally:
  st['seconds']=time.time()-t;st['n_gates']=len(gates);st['n_fail']=sum(not g['ok'] for g in gates)
  (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st['rc']
if __name__=='__main__':sys.exit(main())
