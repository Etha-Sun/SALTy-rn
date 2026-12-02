#!/usr/bin/env python3
"""Compile a static provider-window coverage countermodel, never a native test."""
import argparse,json,os,shutil,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 for n in ['NeonLib','XtRvv','VektoRvv']:(d/n).mkdir()
 files=[('contracts/unified/neon/NeonLib.v','NeonLib/NeonLib.v'),('proof/coq/XtRvv/NeonModel.v','XtRvv/NeonModel.v'),('contracts/unified/rvv/RvvModel.v','VektoRvv/RvvModel.v'),('proof/coq/UstrideWindow.v','UstrideWindow.v')]
 for p,q in files:shutil.copyfile(PKG/p,d/q)
 root=toolchain_root();f=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];f[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','VektoRvv']:f+=['-Q',str(d/n),n]
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 status=dict(command=sys.argv,jobs=a.jobs,scope='Static provider coverage; no native memory experiment or kernel equivalence claim',steps=[],rc=1)
 for _,q in files:
  cmd=['prlimit','--as=34359738368','--','timeout','600',*f,str(d/q)];t=time.monotonic();r=subprocess.run(cmd,env=env,cwd=d,capture_output=True,text=True)
  (d/(Path(q).stem+'.log')).write_text(r.stdout+r.stderr);status['steps'].append(dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3)))
  (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
  if r.returncode:break
 else:
  output=(d/'UstrideWindow.log').read_text();assert output.count('Closed under the global context')==3
  status['rc']=3
 (d/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps(status,indent=2));return status['rc']
if __name__=='__main__':raise SystemExit(main())
