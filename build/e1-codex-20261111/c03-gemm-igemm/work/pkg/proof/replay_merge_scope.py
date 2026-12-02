#!/usr/bin/env python3
"""Reproduce a QCP diagnostic and refute its exact false pure obligations."""
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--regenerate',action='store_true');a=ap.parse_args();assert a.jobs==32
 ledger=json.loads((P/'ledger.json').read_text());assert all(hashlib.sha256((P/f).read_bytes()).hexdigest()==h for f,h in ledger['package_files'].items()if f.startswith('proof/diagnostics/msg30-merge-scope/')or f=='proof/replay_merge_scope.py');assert all(hashlib.sha256(Path(f).read_bytes()).hexdigest()==h for f,h in ledger['external_tools'].items())
 B=P/'proof/diagnostics/msg30-merge-scope';M=json.loads((B/'manifest.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();assert all(sha(B/f)==h for f,h in M['files'].items());D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values());env=json.loads((P/'environment.json').read_text());st=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,formal_complete=False,positive_kernel_fields=0,rc=1,scope=M['scope'],manifest_sha256=sha(B/'manifest.json'),commands=[],compiled=[],failed=[]);start=time.monotonic()
 base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','240',env['env_exec'],*env['coq_flags']]
 for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(group or'Root')),group]
 for group in ['C03Memory','neon_array']:base+=['-Q',str(models/group),group]
 for name,g in M['profiles'].items():(D/name).mkdir();base+=['-Q',str(D/name),g['coq_namespace']]
 st['base_argv']=base
 def save():st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def run(cmd,log,limit):
  t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit);rc,out=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,out=124,((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
  log.write_text(out);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,log=str(log.relative_to(D)))
 save()
 if a.regenerate:
  def native(it):
   name,g=it;R=D/name;shutil.copyfile(B/name/'unit.c',R/'unit.c');cmd=['/usr/bin/time','-v','/usr/bin/prlimit','--as=68719476736','--','/usr/bin/timeout','--kill-after=10','60',env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(R/'unit.c'),'--coq-output-dir='+str(R/'generated'),'--coq-logic-path='+g['qcp_namespace'],'-slp',str(B/'strategies'),'C03Memory','-slp',str(B/'neon-strategies'),'neon_array'];r=run(cmd,R/'qcp.log',80);r['goal_bytes_identical']=r['rc']==0 and sha(R/'generated/unit_goal.v')==g['goal_sha256'];return name,r
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   for name,r in pool.map(native,M['profiles'].items()):st['commands'].append(r);st['compiled'if r['goal_bytes_identical']else'failed'].append('native/'+name);save()
  if st['failed']:return 1
 for name in M['profiles']:
  for f in ['unit_goal.v','Counter.v']:shutil.copyfile(B/name/f,D/name/f)
 for file in ['unit_goal.v','Counter.v']:
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   fs={pool.submit(run,base+[str(D/name/file)],D/name/Path(file).with_suffix('.log'),260):name for name in M['profiles']}
   for fut in cf.as_completed(fs):
    name=fs[fut];r=fut.result();st['commands'].append(r);st['compiled'if r['rc']==0 else'failed'].append(name+'/'+file);save()
  if st['failed']:return 1
 audit=''.join('Require '+g['coq_namespace']+'.Counter.\n'for g in M['profiles'].values())+'Set Printing All.\n'
 for name,g in M['profiles'].items():
  for i,prop in enumerate(g['fields'],1):audit+='Definition checked_'+name+'_'+str(i)+' : ~ '+g['coq_namespace']+'.unit_goal.'+prop+' := '+g['coq_namespace']+'.Counter.counter_'+str(i)+'.\nPrint Assumptions '+g['coq_namespace']+'.Counter.counter_'+str(i)+'.\n'
 (D/'Audit.v').write_text(audit);r=run(base+[str(D/'Audit.v')],D/'Audit.log',260);st['commands'].append(r);log=(D/'Audit.log').read_text();st['queries']=8;st['counterexamples_checked']=r['rc']==0 and log.count('Closed under the global context')==8 and'Axioms:'not in log;st['rc']=3 if st['counterexamples_checked']and not st['failed']else 1;save();print('exact diagnostic negations checked',st['counterexamples_checked']);return st['rc']
if __name__=='__main__':sys.exit(main())
