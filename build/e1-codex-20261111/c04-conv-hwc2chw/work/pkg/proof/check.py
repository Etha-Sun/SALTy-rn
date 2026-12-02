#!/usr/bin/env python3
"""Full c04 package gate: original kernels differ under the recorded witness premise.
A successful complete run returns 0; preflight-only runs always remain partial.
"""
from pathlib import Path
import argparse,hashlib,json,sys,time,concurrent.futures
import frontends,package_audit,kernel_replay
from paths import ROOT,external
P=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def write(p,s):kernel_replay.write(p,s)
def pins():
 l=json.loads((P/'ledger.json').read_text())
 for n,h in l['package_files_sha256'].items():assert sha(P/n)==h,'package changed: '+n
 for n,h in l['external_files_sha256'].items():
  q=P/n if n.startswith('tools/rvv_ptr_lower/')else external(n);assert sha(q)==h,'external changed: '+n
 lib=external(l['intrinsics']['directory']);assert sha(lib/'SHA256SUMS')==l['intrinsics']['manifest_sha256']
 for n,h in l['intrinsics']['files_sha256'].items():assert sha(lib/n)==h,n
 for n,h in l['original_sources_sha256'].items():assert sha(P/'impl'/n)==h,n
 assert sha(P/'cex/expected.json')==l['sealed_cex_expected_sha256'];return l
def execute(cmd,rd,label,limit=1200):
 r=frontends.execute(cmd,rd,label,limit);assert r['rc']==3,label+': non-successful partial stage';return r
def preflight(rd,jobs,stage):
 pins();m=json.loads((P/'proof/kernel/manifest.json').read_text());kernel_replay.validate(m);stage('package and external pins',dict(modules=len(m['modules'])))
 f=frontends.run(rd/'frontend');stage('pinned approved lowering',f)
 a=package_audit.run(rd/'frontend',rd/'contracts');stage('exact bodies, full contracts, mutants, ordinary call sites',a)
 def helpers():
  return execute([sys.executable,P/'proof/helpercheck.py','--jobs',str(jobs),'--run-dir',rd/'helpers','--header-root',rd/'frontend'],rd,'helpercheck')
 def cex():return execute([sys.executable,P/'proof/cex.py','--jobs',str(jobs),'--run-dir',rd/'cex'],rd,'numerical-cex')
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
  fs=[pool.submit(helpers),pool.submit(cex)]
  for x in fs:x.result()
 hs=json.loads((rd/'helpers/status.json').read_text());cs=json.loads((rd/'cex/status.json').read_text());assert hs['helper_difftest_passed']and hs['configurations']==16 and cs['cex_passed']and cs['memory_experiments_executed']is False
 for b in cs['builds'].values():assert '-ffp-contract=off'in b['command']and '-fno-fast-math'in b['command']
 stage('actual scalar/copy bodies and original C/QEMU finite differences',dict(helper_configurations=16,cex_configurations=cs['configuration_count'],finite_A='00000000',finite_B='3f800000'))
 return m
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,choices=[32],default=32);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--preflight-only',action='store_true');o=p.parse_args();rd=o.run_dir.resolve()
 if rd.exists()and(not rd.is_dir()or any(rd.iterdir())):p.error('run-dir must be empty')
 rd.mkdir(parents=True,exist_ok=True);t=time.monotonic();st=dict(schema='c04-MSG38-package-gate-v1',argv=[sys.executable,*sys.argv],cwd=str(Path.cwd()),jobs=32,rc=1,partial=True,passed=False,whole_kernel_proved=False,formal_counterexample_from_C_contracts_proved=False,phase='checking',gates=[],check_py_sha256=sha(Path(__file__)),ledger_sha256=sha(P/'ledger.json'),kernel_manifest_sha256=sha(P/'proof/kernel/manifest.json'))
 def stage(name,result):st['gates'].append(dict(name=name,passed=True,result=result));write(rd/'status.json',st);print('PASS '+name,flush=True)
 write(rd/'status.json',st)
 try:
  m=preflight(rd,32,stage)
  if o.preflight_only:st.update(rc=3,phase='preflight-finished',verdict='PARTIAL_FORMAL_REPLAY_PENDING')
  else:
   q=kernel_replay.qcp_replay(rd/'QCP',m,32);stage('fresh eight C units and exact frozen generated goals',dict(units=len(q['commands'])))
   c=kernel_replay.coq_replay(rd/'Coq',m,32);stage('fresh full source closure, exact VC_Correct, symbolic entry and STANDARD audits',dict(modules=c['compiled'],roots=c['roots']))
   st.update(rc=0,partial=False,passed=True,phase='finished',whole_kernel_proved=True,formal_counterexample_from_C_contracts_proved=True,verdict='ORIGINALS_NOT_EQUIVALENT_UNDER_RECORDED_WITNESS_MODEL_PREMISE')
 except Exception as e:st.update(error=repr(e),phase='failed',verdict='FAILED')
 finally:st['seconds']=round(time.monotonic()-t,3);write(rd/'status.json',st)
 print('rc=%s partial=%s %s'%(st['rc'],st['partial'],rd/'status.json'),flush=True);return st['rc']
if __name__=='__main__':sys.exit(main())
