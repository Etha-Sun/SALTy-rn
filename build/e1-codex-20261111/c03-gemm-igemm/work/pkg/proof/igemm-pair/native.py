#!/usr/bin/env python3
"""Regenerate every public call-chain unit with pinned QCP and compare literal raw goals."""
import argparse,concurrent.futures as cf,hashlib,json,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[2];B=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32;D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);M=json.loads((B/'manifest.json').read_text());env=json.loads((P/'environment.json').read_text());st=dict(rc=1,formal_complete=False,partial=True,jobs=32,argv=[sys.executable,*sys.argv],commands=[],matched=[],failed=[]);start=time.monotonic()
 def one(task):
  name,u=task;out=D/name;out.mkdir();src=B/u['source'];assert sha(src)==u['source_sha256'];assert sha(B/u['raw_goal'])==u['raw_goal_sha256'];cmd=['/usr/bin/prlimit','--as=68719476736','--','/usr/bin/timeout','--kill-after=10','180',env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(src),'--coq-output-dir='+str(out/'goal'),'--coq-logic-path='+u['goal_module'].rsplit('.',1)[0],'-slp',str(P/'proof/strategies'),'C03Memory','-slp',str(P/'vendor/intrinsics-v1.6.6/neon/strategies'),'neon_array'];t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=205);rc,stdout,stderr=r.returncode,r.stdout,r.stderr
  except subprocess.TimeoutExpired as ex:rc,stdout,stderr=124,str(ex),''
  (out/'qcp.stdout').write_text(stdout);(out/'qcp.stderr').write_text(stderr);g=out/'goal/unit_goal.v';ok=rc==0 and g.exists()and g.read_bytes()==(B/u['raw_goal']).read_bytes();return name,ok,dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,raw_goal_sha256=sha(g)if g.exists()else None,source_sha256=sha(src))
 with cf.ThreadPoolExecutor(max_workers=32)as ex:
  for n,ok,r in ex.map(one,M['units'].items()):st['matched'if ok else'failed'].append(n);st['commands'].append(r);st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 st['rc']=3 if not st['failed']else 1;st['all_native_goals_identical']=not st['failed'];(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print(len(st['matched']),st['failed']);return st['rc']
if __name__=='__main__':raise SystemExit(main())
