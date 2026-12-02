from environment import repo_root
#!/usr/bin/env python3
"""Fresh evidence gate. Incomplete or failed checks always return nonzero.
No update switches are accepted. A strict counterexample is a valid negative
result; finite tolerance samples never substitute for the global theorem.
"""
import os,argparse,hashlib,json,pathlib,re,subprocess,sys,time,traceback
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
sys.path.insert(0,str(P/'cex'))
import run as cex
import build_coq,model_difftest,strategy_check,intrinsic_difftest
import kernel_rvv,kernel_neon,kernel_comparator,kernel_observer,kernel_tolerance,contract_check,b1_check,assumption_audit

def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);a=ap.parse_args()
 d=pathlib.Path(a.run_dir).resolve()
 if a.jobs!=32:ap.error('this experiment requires --jobs 32')
 if d.exists() and any(d.iterdir()):ap.error('--run-dir must be empty')
 d.mkdir(parents=True,exist_ok=True);start=time.time()
 st={'argv':[sys.executable,*sys.argv],'command':__import__('shlex').join([sys.executable,*sys.argv]),'cwd':str(pathlib.Path.cwd()),'run_dir':str(d),'jobs':a.jobs,'partial':True,'passed':False,'whole_kernel_verified':False,'rc':1,'gates':[],'pending':[]}
 def gate(name,fn):
  st['running_gate']=name;(d/'status.json').write_text(json.dumps(st,ensure_ascii=False,indent=2));t=time.time();res=fn();
  if isinstance(res,dict):assert res.get('rc',0)==0 and not res.get('partial',False),(name,res)
  st['gates'].append({'name':name,'ok':True,'seconds':round(time.time()-t,3),'result':res});print('PASS',name,flush=True)
 try:
  ledger=json.loads((P/'ledger.json').read_text())
  def identity():
   for name,h in ledger['package_files'].items():assert sha(P/name)==h,name
   for name,h in ledger['external_files'].items():assert sha(name)==h,name
   expected={'qs8-vmul-minmax-fp32.Bopt-rvv.c':'124bfe15042a595bbf7b286995c6298a2b4d0d534c2d3b980e1ebdf9db08d614','qs8-vmul-minmax-fp32.A-neon.c':'cb4168849636fc68af462e57bcf80141316833b34dca0c7861f1b6dfa26cb390','qs8-vmul-minmax-fp32.harness.c':'000b65e232df18d9df67ef8c0443d0cecb871f899904c48112aa7113170edafd'}
   assert ledger['originals']==expected
   for name,h in expected.items():assert sha(P/'impl'/name)==h,name
   return {'package_files':len(ledger['package_files']),'external_files':len(ledger['external_files'])}
  gate('identity and pinned tools/library',identity)
  def contracts():
   lib=pathlib.Path(ledger['unified_library']);cov={}
   for arch,suffix,prefix,headers in [('neon','A-neon','qcpo_',['neon/neon_contracts.h']),('rvv','Bopt-rvv','qcp_p_',[f'rvv/rvv_contracts_vlen{v}.h' for v in (128,256,512)])]:
    src=(P/f'impl/qs8-vmul-minmax-fp32.{suffix}.c').read_text();names=set(re.findall(r'\b((?:__riscv_|v)\w+)\s*\(',src))
    for h in headers:
     text=(lib/h).read_text()
     for n in names:
      k=n if 'vsetvl' in n else prefix+n.removeprefix('__riscv_')
      assert re.search(r'\b'+k+r'\s*\(',text),(h,k)
     cov[h]=len(names)
   return cov
  gate('unified v1.6 native call coverage',contracts)
  def sources():
   for p in list((P/'proof').rglob('*.v'))+list((P/'spec').rglob('*.v')):
    t=re.sub(r'\(\*.*?\*\)',' ',p.read_text(),flags=re.S)
    assert not re.search(r'\b(Admitted|Axiom|Parameter|admit)\b|\btimeout\s+\d+|addr_of_arrow_field_inv',t),str(p)
   assert all('-ffp-contract=off' in rec['command'] for rec in json.loads((P/'cex/build-flags.json').read_text())['requirements'])
   return True
  gate('proof source and environment preconditions',sources)
  def observations():
   strict=(P/'spec.c').read_text();observer=(P/'spec-observe.c').read_text();tolerance=(P/'spec-tolerance.c').read_text()
   requirement=lambda s:re.search(r'\n Require (.*?)\n Ensure ',s,re.S).group(1)
   assert requirement(strict)==requirement(observer),'strict/functional public domains differ'
   assert requirement(tolerance)=='qs8_tolerance_domain(sc,oz) && '+requirement(strict)
   assert 'Ensure __return == 1 &&' in strict and 'if(out_a[i]!=out_b[i]) return 0;' in strict
   assert 'Ensure qs8_tolerance_lists(' in tolerance
   return {'strict_domain_preserved':True,'strict_counterexample_target_preserved':True,'candidate_extra_condition':'qs8_tolerance_domain(sc,oz)','candidate_label':'[VEKTO-R-候选]'}
  gate('strict domain and separate conditional observation',observations)
  def lower():
   tool=P/ledger['rule_tool'];config=P/ledger['neon_config'];assert sha(tool)=='f9c2265ccadf7ca52bc47f248fe37e94c6d8c41db9ebf6ee3ff70511bae68cc2'
   out=d/'lower-rvv';out.mkdir();cmd=['python3',str(tool),'--out-dir',str(out),str(P/'impl/qs8-vmul-minmax-fp32.Bopt-rvv.c')]
   p=subprocess.run(cmd,capture_output=True,timeout=300,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(R)));(d/'lower-rvv.log').write_bytes(p.stdout+p.stderr);assert p.returncode==0,p.stderr.decode()
   fn='qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c';assert (out/fn).read_bytes()==(P/'proof/lowered/rvv'/fn).read_bytes()
   for f in ['qcp_rvv_ptr_ops.h','qcp_rvv_ptr_ops.proto.h']:assert (out/f).read_bytes()==(P/'proof/lowered/rvv'/f).read_bytes()
   inp=d/'neon-unit-v16b.i';q=subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(P/'proof/frontend/unit.c'),'-o',str(inp)],capture_output=True,timeout=60);assert q.returncode==0,q.stderr.decode()
   out=d/'lower-neon';out.mkdir();cmd2=['python3',str(tool),'--isa','neon','--preprocessed','--config',str(config),'--entry','test_neon','--out-dir',str(out),str(inp)]
   q=subprocess.run(cmd2,capture_output=True,timeout=300,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(R)));(d/'lower-neon.log').write_bytes(q.stdout+q.stderr);assert q.returncode==0,q.stderr.decode()
   fn='neon-unit-v16b.normalized.c';assert (out/fn).read_bytes()==(P/'proof/lowered/neon'/fn).read_bytes()
   for f in ['qcp_neon_ptr_ops.h','qcp_neon_ptr_ops.proto.h']:assert (out/f).read_bytes()==(P/'proof/lowered/neon'/f).read_bytes()
   return [cmd,cmd2]
  gate('approved rule tool rerun and exact lowered C identity',lower)
  gate('original QEMU counterexample and finite tolerance grid',lambda:cex.run(d/'original')['configs'])
  gate('native lowered bodies and generated copy bodies executed',lambda:cex.run(d/'lowered',lowered=True)['configs'])
  def equal_outputs():
   for f in (d/'original').glob('*.out'):assert f.read_bytes()==(d/'lowered'/f.name).read_bytes(),f.name
   low=(P/'proof/lowered/neon/neon-unit-v16b.normalized.c').read_text();native=(P/'proof/lowered/neon/native-body.c').read_text()
   assert low[low.index('void test_neon('):]==native[native.index('void test_neon('):]
   harness=(P/'cex/originals.c').read_text();assert '#include "../proof/lowered/neon/native-body.c"' in harness
   assert '#include "qcp_neon_ptr_ops.h"' in native
   assert 'qcp_copy_int8x8_t(' in low and 'qcp_p_copy_vint8m2_t(' in (P/'proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c').read_text()
   assert not re.search(r'#define\s+qcp_(?:p_)?copy_',harness)
   assert '#include "../proof/comparator/compare.c"' in (P/'cex/comparator-native.c').read_text()
   assert 'check_comparator(65536)' in harness and 'check_comparator(sizes[k])' in harness
   assert 'compare_bytes(n,out,comparator_copy)==0' in harness
   for sub in ['original','lowered']:
    records=json.loads((d/sub/'cex-status.json').read_text())['records']
    builds=[x['command'] for x in records if 'cc' in x['command']]
    assert len(builds)==2 and all('-ffp-contract=off' in x and str(P/'cex/comparator-native.c') in x for x in builds)
   return {'configurations':11,'elements_per_configuration':1312211}
  gate('original/lowered equality and copy include/call closure',equal_outputs)
  gate('fresh Coq library/composition/structural lemmas',lambda:build_coq.run(d/'coq',a.jobs))
  gate('regenerated Coq model tests from fresh ORIGINAL QEMU outputs',lambda:model_difftest.run(d/'original',d/'coq',a.jobs))
  def intrinsics():
   result=intrinsic_difftest.run(d/'intrinsics',d/'coq',a.jobs,package=P)
   builds=[x['command'] for x in result['records'] if 'cc' in x['command']]
   assert len(builds)==2 and all('-ffp-contract=off' in c for c in builds)
   hardware=[x for x in result['records'] if any('qemu-' in y for y in x['command'])]
   assert len(hardware)==10,len(hardware)
   return result
  gate('per-intrinsic hardware/Coq differential replay',intrinsics)
  gate('checked array strategies',lambda:strategy_check.run(d/'strategies'))
  gate('checked public RDMap and NEON byte-view strategies',lambda:strategy_check.run_public(d/'public-strategies',d/'coq'))
  gate('NEON complete public body interface',lambda:kernel_neon.run(d/'neon-body',d/'coq',d/'public-strategies',a.jobs))
  gate('RVV complete public body interfaces 128/256/512',lambda:kernel_rvv.run(d/'rvv-body',d/'coq',d/'public-strategies',a.jobs))
  gate('body/bridge byte contracts and executable negative mutations',lambda:contract_check.run(d/'public-contracts',{'neon':str(d/'neon-body/generated/unit.c'),**{str(v):str(d/'rvv-body'/str(v)/'generated/unit.c') for v in (128,256,512)}}))
  gate('complete comparator body and caller contract',lambda:kernel_comparator.run(d/'comparator',d/'coq',d/'public-strategies',a.jobs))
  gate('complete functional observer and checked call contracts',lambda:kernel_observer.run(d/'observer',d/'coq',d/'public-strategies',a.jobs))
  gate('complete XNNPACK-domain tolerance observer [VEKTO-R-候选]',lambda:kernel_tolerance.run(d/'tolerance-observer',d/'coq',d/'public-strategies',a.jobs))
  goals=[d/'neon-body/flat_goal.v',d/'comparator/flat_goal.v']+[d/'rvv-body'/str(v)/'flat_goal.v' for v in (128,256,512)]+[d/'observer'/str(v)/'flat_goal.v' for v in (128,256,512)]+[d/'tolerance-observer'/str(v)/'flat_goal.v' for v in (128,256,512)]
  gate('fresh B1 explicit point-address scan',lambda:b1_check.run(d/'b1',goals))
  gate('Print Assumptions canonical STANDARD allowlist',lambda:assumption_audit.run(d,d/'coq',ledger['allowlist']))
  gate('final input identity unchanged',identity)
  st.update(strict_equivalent=False,conditional_tolerance_proved=True,verification_scope='public bodies, strict counterexample, XNNPACK-domain tolerance [VEKTO-R-候选]',kernel_body_interfaces_checked=True,functional_observer_checked=True,tolerance_observer_checked=True,whole_kernel_verified=True,partial=False,passed=True,rc=0,verdict='PASS: original strict counterexample; complete conditional tolerance proof [VEKTO-R-候选]')
 except Exception as e:
  st['rc']=1;st['verdict']='FAIL';st['error']=str(e);(d/'exception.txt').write_text(traceback.format_exc());print('FAIL',e,flush=True)
 finally:
  st['seconds']=round(time.time()-start,3);st['ledger_sha256']=sha(P/'ledger.json');st['check_sha256']=sha(__file__)
  (d/'status.json').write_text(json.dumps(st,ensure_ascii=False,indent=2));print(st['verdict'],flush=True)
 return st['rc']
if __name__=='__main__':sys.exit(main())
