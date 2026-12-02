#!/usr/bin/env python3
"""Generate full annotated C units and actual QCP VCs, with finite budgets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean');ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def main():
 p=argparse.ArgumentParser();p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=32)
 p.add_argument('--vlens',nargs='+',type=int,default=[128,256,512]);p.add_argument('--sides',nargs='+',choices=['neon','rvv'],default=['neon','rvv']);a=p.parse_args();rd=a.run_dir.resolve()
 if rd.exists() and any(rd.iterdir()):p.error('run-dir must be empty')
 rd.mkdir(parents=True,exist_ok=True)
 st={'argv':[sys.executable]+sys.argv,'cwd':str(Path.cwd()),'jobs':a.jobs,'partial':True,'kernel_proved':False,'process_memory_GiB':16,'process_timeout_seconds':900,'results':[]}
 def one(item):
  side,vlen=item;d=rd/f'{side}{vlen}';ns=f'C13{side.capitalize()}{vlen}'
  gen=[sys.executable,str(PKG/'proof/gen_units.py'),'--side',side,'--vlen',str(vlen),'--out-dir',str(d)]
  t=time.time();r=subprocess.run(gen,capture_output=True,text=True,timeout=120);assert r.returncode==0,r.stderr
  cmd=[str(ENV),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
       '--input-file='+str(d/'kernel.c'),'--coq-output-dir='+str(d/'coq'),'--coq-logic-path='+ns,'-slp',str(d),ns]
  try:
   q=subprocess.run(cmd,capture_output=True,text=True,timeout=900,preexec_fn=limit);rc=q.returncode;text=q.stdout+q.stderr
  except subprocess.TimeoutExpired:rc=124;text='outer QCP timeout900\n'
  (d/'qcp.log').write_text(text)
  g=d/'coq/kernel_goal.v';rows={'side':side,'vlen':vlen,'namespace':ns,'generation_argv':gen,'qcp_argv':cmd,'rc':rc,'seconds':time.time()-t}
  rows['unit_sha256']=hashlib.sha256((d/'kernel.c').read_bytes()).hexdigest()
  if g.exists():rows['goal_sha256']=hashlib.sha256(g.read_bytes()).hexdigest()
  return rows
 rc=1;start=time.time()
 try:
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:st['results']=list(pool.map(one,[(s,v) for v in a.vlens for s in a.sides]))
  rc=3 if all(r['rc']==0 for r in st['results']) else 1
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
