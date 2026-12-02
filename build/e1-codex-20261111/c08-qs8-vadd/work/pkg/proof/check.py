#!/usr/bin/env python3
"""Fresh complete gate: original counterexample plus A/Bopt_fixed equivalence.
No partial collection returns zero. All tools, sources, contracts, and models
are pinned by ledger.json; every C VC is assembled against VC_Correct.
"""
import argparse,concurrent.futures as cf,hashlib,json,os,re,shutil,subprocess,sys,threading,time
from pathlib import Path
from assumptions import audit
from contract_eq import extract,equal
from gen_rvv_unit import tokens
PKG=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def files():return sorted(str(p.relative_to(PKG)) for p in PKG.rglob('*') if p.is_file() and p.name!='ledger.json' and '__pycache__' not in p.parts)
def main():
 ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True)
 a=ap.parse_args()
 if a.jobs!=32:ap.error('--jobs 32 required')
 rd=a.run_dir.resolve()
 if rd.exists() and any(rd.iterdir()):ap.error('empty run directory required')
 rd.mkdir(parents=True,exist_ok=True);l=json.loads((PKG/'ledger.json').read_text());root=Path(l['repository']);lib=Path(l['library']['path']);lock=threading.Lock();start=time.monotonic()
 st={'argv':[sys.executable,*sys.argv],'cwd':os.getcwd(),'jobs':32,'partial':True,'passed':False,'equivalence_proved':False,'finished':False,'rc':None,'gates':[],'commands':[],'ledger_sha256':sha(PKG/'ledger.json'),'units':{}}
 def save():(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def gate(name,ok,detail=None):
  with lock:st['gates'].append({'name':name,'passed':bool(ok),'detail':detail});save()
  if not ok:raise RuntimeError(name)
 def run(cmd,name,seconds=7200,expected=0,cwd=PKG):
  cmd=[str(x) for x in cmd];log=rd/(name+'.log');log.parent.mkdir(parents=True,exist_ok=True);t=time.monotonic()
  with log.open('w') as out:r=subprocess.run(cmd,cwd=cwd,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(root)),stdout=out,stderr=subprocess.STDOUT,timeout=seconds)
  with lock:st['commands'].append({'argv':cmd,'cwd':str(cwd),'rc':r.returncode,'seconds':round(time.monotonic()-t,3),'log':str(log)});save()
  gate(name,r.returncode==expected,{'rc':r.returncode,'expected':expected});return log
 def py(script,*args):return [sys.executable,PKG/'proof'/script,*args]
 def jsonfile(p):return json.loads(Path(p).read_text())
 def b1(p):
  s=re.sub(r'\(\*.*?\*\)',' ',Path(p).read_text(),flags=re.S)
  gate('B1 '+str(Path(p).relative_to(rd) if rd in Path(p).parents else p),not re.search(r'\b(?:Admitted|admit|Axiom|Parameter)\b|addr_of_arrow_field_inv|\btimeout\s+\d',s))
 def unit(side,v,qd):
  ns='C08Neon' if side=='neon' else ('C08Spec' if side=='spec' else 'C08Rvv')+str(v)
  run(py('run_qcp.py','--jobs','32','--unit-dir',qd,'--namespace',ns),'qcp-'+ns,seconds=1000)
  goal=qd/'out/unit_goal.v';text=goal.read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',text[text.index('Module Type VC_Correct'):])
  gate(ns+' actual VC field count',len(fields)==(389 if side=='neon' else 11 if side=='spec' else 60),len(fields))
  proof=rd/('proof-'+ns)
  run(py('probe_vcs.py','--jobs','32','--model-dir',rd/'models','--qcp-dir',qd,'--strategy-goal',qd/'strategy/qs8_array_strategy_goal.v','--side',side,'--vlen',str(v),'--run-dir',proof,'--complete-unit'),'prove-'+ns)
  result=jsonfile(proof/'status.json');gate(ns+' complete typed VC_Correct',result['rc']==0 and not result['partial'] and result['c_kernel_proved'] and result['compiled']==len(fields))
  audit((proof/'FinalCheck.log').read_text(),len(fields))
  for name,typ in fields:b1(proof/(name+'.v'))
  b1(proof/'FinalCheck.v')
  with lock:st['units'][ns]={'vc_fields':len(fields),'status':str(proof/'status.json'),'unit_sha256':sha(qd/'unit.c'),'goal_sha256':sha(goal)};save()
  return qd
 save()
 try:
  gate('package file set',files()==sorted(l['package_sha256']))
  gate('package identities',all(sha(PKG/p)==h for p,h in l['package_sha256'].items()))
  gate('pinned external identities',all(sha(p)==h for p,h in l['external_sha256'].items()))
  gate('release manifest',sha(lib/'SHA256SUMS')==l['library']['manifest_sha256'])
  manifest={name.removeprefix('./'):h for h,name in (x.split(None,1) for x in (lib/'SHA256SUMS').read_text().splitlines())}
  gate('all selected release files',all(manifest[p]==sha(lib/p) for p in l['library']['files']))
  for p in (PKG/'proof').glob('*.v'):b1(p)
  # Frozen original + the exact semantic patch, no fuzzy application.
  patchdir=rd/'patch';patchdir.mkdir();original=PKG/'impl/qs8-vadd-minmax.Bopt-rvv.c';shutil.copyfile(original,patchdir/original.name)
  run(['patch','--batch','--fuzz=0','-p1','-i',PKG/'variants/Bopt_fixed-output-zero-point.patch'],'semantic-patch',seconds=30,cwd=patchdir)
  fixed=rd/'variants/qs8-vadd-minmax.Bopt_fixed-rvv.c';fixed.parent.mkdir();shutil.copyfile(patchdir/original.name,fixed)
  gate('variant exactly the reviewed patch',fixed.read_bytes()==(PKG/'variants'/fixed.name).read_bytes())
  gate('frozen sources',all(sha(PKG/'impl'/p)==h for p,h in l['source_sha256'].items()))
  lower=PKG/'tools/rvv_ptr_lower/rvv_ptr_lower.py'
  run([sys.executable,'-I',lower,original,'--isa','rvv','--entry','test_rvv','--out-dir',rd/'rvv-original'],'lower-rvv-original',seconds=700)
  run([sys.executable,'-I',lower,fixed,'--isa','rvv','--entry','test_rvv','--out-dir',rd/'rvv-fixed'],'lower-rvv-fixed',seconds=700)
  run(py('lower_neon.py','--out-dir',rd/'neon'),'lower-neon',seconds=1300)
  for key,where in [('rvv',rd/'rvv-original'),('fixed',rd/'rvv-fixed'),('neon',rd/'neon')]:
   for p in l['lowered'][key]:gate('deterministic '+key+' '+p,sha(where/p)==sha(PKG/'proof/lowered'/key/p))
  ne=rd/'neon/unit.kernel.c';rv=rd/'rvv-fixed/qs8-vadd-minmax.Bopt_fixed-rvv.lowered.c'
  # Close the actual C calls; the only ordinary helper is the reviewed assert adapter.
  for side,p,headers in [('neon',ne,[lib/'neon/neon_contracts.h']),('rvv',rv,[lib/f'rvv/rvv_contracts_vlen{v}.h' for v in [128,256,512]])]:
   text=re.sub(r'/\*.*?\*/|//[^\n]*',' ',p.read_text(),flags=re.S);calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',text))
   syntax={'test_neon','test_rvv','if','for','while','sizeof','assert','qcp_assert'}
   actual=calls-syntax
   gate(side+' no unreviewed callees',all(re.fullmatch(r'qcpo_\w+|qcp_copy_\w+|qcp_p_\w+|__riscv_vsetvl\w+',x) for x in actual),sorted(actual))
   gate(side+' every actual call has a release provider',all(re.search(r'\b'+re.escape(x)+r'\s*\(',h.read_text()) for h in headers for x in actual))
  host=(PKG/'difftest/original.c').read_text()
  gate('real generated helper bodies executed by native harness',all(x in host for x in ['qcp_neon_ptr_ops.h','unit.kernel.c','qs8-vadd-minmax.Bopt-rvv.lowered.c','qs8-vadd-minmax.Bopt_fixed-rvv.lowered.c']) and not re.search(r'#define\s+(?:qcp_copy_|qcp_p_copy_)',host))
  for extended,cases,configs in [(False,2565,80),(True,6156,44)]:
   out=rd/('native-extended' if extended else 'native-standard')
   cmd=[sys.executable,PKG/'difftest/run_original.py','--jobs','32','--lowered-neon-dir',rd/'neon','--fixed-dir',rd/'rvv-fixed','--run-dir',out]
   cmd+=['--extended'] if extended else ['--lowered-dir',rd/'rvv-original']
   run(cmd,'native-extended' if extended else 'native-standard',seconds=1500)
   data=jsonfile(out/'status.json');gate(out.name+' all comparisons',data['rc']==0 and data['fixed_regression_passed'] and data['configs']==configs and data['cases_per_config']==cases)
   if not extended:gate('original C/QEMU counterexample preserved',data['counterexample_confirmed'])
   compiles=[x['argv'] for x in data['commands'] if len(x['argv'])>1 and x['argv'][1]=='cc'];gate(out.name+' compiler premises',bool(compiles) and all('-ffp-contract=off' in c and '-static' in c for c in compiles))
  run(py('check_lane.py','--jobs','32','--run-dir',rd/'models'),'fresh-models-and-witness',seconds=3800)
  gate('fresh mathematical checks',jsonfile(rd/'models/status.json')['rc']==0)
  # Re-check every numerical/length condition of the concrete witness against the actual Require.
  values=dict(batch=1,a=1000,b=2000,out_a=3000,out_b=4000,params=5000,A=[0]*8,B=[0]*8,azp=0,bzp=0,bias=536870912,am=1048576,bm=1048576,sh=30,ozp=4,omin=-128,omax=127,Zlength=len)
  for v in [128,256,512]:
   header=(PKG/f'contracts/callees-vlen{v}.h').read_text();gate('reviewed kernel contracts '+str(v),all(extract(header,n)[1]==';' for n in ['test_neon','test_rvv']))
  # Each kernel proof uses an empty goal/proof directory and the fresh models above.
  targets={}
  for side,v in [('neon',128),('rvv',128),('rvv',256),('rvv',512)]:
   q=rd/('unit-neon' if side=='neon' else f'unit-rvv{v}');targets[(side,v)]=q
   run(py('gen_neon_unit.py' if side=='neon' else 'gen_rvv_unit.py',*(['--vlen',str(v)] if side=='rvv' else []),'--lowered',ne if side=='neon' else rv,'--out-dir',q),'generate-'+q.name,seconds=120)
   expected=lib/('neon/neon_contracts.h' if side=='neon' else f'rvv/rvv_contracts_vlen{v}.h');gate(q.name+' exact shared intrinsic contracts prefix',(q/'unit.c').read_text().startswith(expected.read_text()))
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda x:unit(x[0][0],x[0][1],x[1]),targets.items()))
  specdirs=[]
  for v in [128,256,512]:
   q=rd/f'unit-spec{v}';specdirs.append((v,q));run(py('gen_spec_unit.py','--vlen',str(v),'--neon-unit',targets[('neon',128)]/'unit.c','--rvv-unit',targets[('rvv',v)]/'unit.c','--out-dir',q),'generate-spec'+str(v),seconds=120)
   shutil.copyfile(targets[('rvv',v)]/'Model.v',q/'Model.v');text=(q/'unit.c').read_text();review=(PKG/f'contracts/callees-vlen{v}.h').read_text()
   for name in ['test_neon','test_rvv']:gate('exact callee signature/With/Require/Ensure '+str(v)+' '+name,equal(extract(review,name),extract(text,name)))
   mutation=jsonfile(q/'contract-equality.json');gate('contract mutation negatives '+str(v),mutation['exact'] and len(mutation['mutations'])==12 and all(x['rejected'] for x in mutation['mutations']))
   startc=text.index('int equivalent(');comment=text[text.index('/*@',startc):];req=comment.split('Require',1)[1].split('Ensure',1)[0];pure=req[:req.index('CharArray::full')].strip().removesuffix('&&').strip()
   for atom in pure.split('&&'):
    atom=atom.strip()
    if atom.startswith('vsl_ok('):gate('witness legal vf '+str(v),atom==f'vsl_ok({v//4},vf)')
    else:gate('witness Require '+atom,bool(eval(atom,{'__builtins__':{}},values)))
   gate('comparator C body tokens',tokens((PKG/'spec.c').read_text().split('int equivalent(',1)[1])==tokens(text.split('int equivalent(',1)[1]))
  with cf.ThreadPoolExecutor(max_workers=32) as ex:list(ex.map(lambda item:unit('spec',item[0],item[1]),specdirs))
  # Demonstrate that a selected subset cannot accidentally acquire PASS/zero.
  partial=rd/'partial-negative';first='equivalent_safety_wit_1'
  run(py('probe_vcs.py','--jobs','32','--model-dir',rd/'models','--qcp-dir',specdirs[0][1],'--strategy-goal',specdirs[0][1]/'strategy/qs8_array_strategy_goal.v','--side','spec','--run-dir',partial,'--complete-unit','--only',first),'partial-negative',seconds=2000,expected=3)
  ps=jsonfile(partial/'status.json');gate('partial run is nonzero/unproved',ps['rc']==3 and ps['partial'] and not ps['c_kernel_proved'])
  run([sys.executable,PKG/'difftest/check_intrinsics.py','--jobs','32','--neon-lowered',ne,'--rvv-lowered',rv,'--run-dir',rd/'intrinsic-model-difftest'],'intrinsic-model-difftest')
  dt=jsonfile(rd/'intrinsic-model-difftest/status.json');gate('all actual intrinsic model difftests rerun',dt['rc']==0 and dt['passed'] and set(dt['coverage'])=={'neon','rvv'})
  gate('identities unchanged at finish',sha(PKG/'ledger.json')==st['ledger_sha256'] and all(sha(PKG/p)==h for p,h in l['package_sha256'].items()) and all(sha(p)==h for p,h in l['external_sha256'].items()))
  st.update(rc=0,partial=False,passed=True,equivalence_proved=True,original_counterexample_confirmed=True,finished=True,verdict='Original A != Bopt; original A == Bopt_fixed under the explicit contracts, VLEN 128/256/512')
 except Exception as e:
  st.update(rc=1,partial=True,passed=False,equivalence_proved=False,finished=True,error=repr(e),verdict='INCOMPLETE / FAILED GATE');print(repr(e),file=sys.stderr)
 st['seconds']=round(time.monotonic()-start,3);save();print(st['verdict'],flush=True);return st['rc']
if __name__=='__main__':raise SystemExit(main())
