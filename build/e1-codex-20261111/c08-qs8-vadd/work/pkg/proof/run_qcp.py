#!/usr/bin/env python3
"""Record bounded QCP/StrategyCheck generation, without claiming a C proof."""
import argparse,json,subprocess,time,sys
from pathlib import Path
ROOT=Path('/srv/home/yuechunsun/tools/lean')
def main():
 p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--unit-dir',type=Path,required=True)
 p.add_argument('--namespace',required=True);p.add_argument('--jobs',type=int,default=32)
 a=p.parse_args();d=a.unit_dir.resolve()
 if a.jobs!=32:p.error('--jobs 32 required')
 if (d/'out').exists():p.error('fresh output directory required')
 (d/'out').mkdir();(d/'strategy').mkdir()
 commands=[];s={'argv':[sys.executable,*sys.argv],'jobs':32,'stage':'symbolic_execution','c_kernel_proved':False,'finished':False,'rc':None,'commands':commands}
 def save():(d/'qcp-status.json').write_text(json.dumps(s,indent=2)+'\n')
 save()
 for tool,file,out in [('StrategyCheck','qs8_array.strategies','strategy'),('qcp','unit.c','out')]:
  cmd=['timeout','900','prlimit','--as=103079215104','--',str(ROOT/'.local/qcp/env-exec.sh'),tool,'--arch=64','--endian=little','--no-exec-info',f'--input-file={d/file}',f'--coq-output-dir={d/out}',f'--coq-logic-path={a.namespace}']
  if tool=='qcp':cmd.insert(cmd.index('--arch=64'),'--no-float-finite-vc')
  t=time.monotonic()
  with (d/(tool+'.log')).open('w') as f:r=subprocess.run(cmd,cwd=d,stdout=f,stderr=subprocess.STDOUT,timeout=910)
  commands.append({'argv':cmd,'rc':r.returncode,'seconds':round(time.monotonic()-t,3)});save()
  if r.returncode:s.update(finished=True,rc=r.returncode);save();return r.returncode
 s.update(finished=True,rc=0);save();return 0
if __name__=='__main__':raise SystemExit(main())
