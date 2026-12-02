#!/usr/bin/env python3
"""Generate and check the actual comparator/equivalent C bodies for one profile."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean');ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(32*1024**3,32*1024**3))
def main():
 p=argparse.ArgumentParser();p.add_argument('--kernel-unit',type=Path,required=True);p.add_argument('--vlen',type=int,required=True)
 p.add_argument('--models-dir',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=32)
 a=p.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);cd=rd/'coq';cd.mkdir(exist_ok=True)
 ns=f'C13Bridge{a.vlen}';start=time.time();st={'argv':[sys.executable]+sys.argv,'jobs':a.jobs,'commands':[],'passed':False,'partial':True};rc=1
 def run(cmd,name,timeout=900):
  cmd=list(map(str,cmd));t=time.time()
  with (rd/(name+'.log')).open('w') as f:r=subprocess.run(cmd,cwd=PKG.parent,stdout=f,stderr=f,timeout=timeout,preexec_fn=limit)
  st['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t});assert r.returncode==0,name
 try:
  run([sys.executable,PKG/'proof/gen_bridge.py','--kernel-unit',a.kernel_unit.resolve(),'--out-dir',rd],'generation')
  run([ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'spec.c'),'--coq-output-dir='+str(cd),'--coq-logic-path='+ns],'qcp')
  run([sys.executable,PKG/'proof/prove_unit.py','--goal',cd/'spec_goal.v','--namespace',ns,'--models-dir',a.models_dir.resolve(),'--out-dir',rd/'checked','--jobs',a.jobs],'coq',1800)
  proof=json.loads((rd/'checked/status.json').read_text());assert proof['passed'] and not proof['partial']
  for n in ['spec.c','coq/spec_goal.v']:st[n+'_sha256']=hashlib.sha256((rd/n).read_bytes()).hexdigest()
  st['passed']=True;st['partial']=False;rc=0
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
