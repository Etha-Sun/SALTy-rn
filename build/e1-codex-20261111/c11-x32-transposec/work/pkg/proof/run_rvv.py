#!/usr/bin/env python3
"""Generate actual RVV kernel VCs for all three VLENs, with bounded QCP processes.
This is a development generation stage; successful completion returns 3, not gate 0.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
import hashlib,json,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',required=True,type=int);ap.add_argument('--run-dir',required=True,type=Path)
 ap.add_argument('--qcp-timeout',type=int,default=1800)
 ap.add_argument('--exec-info',action='store_true',help='Stream QCP progress into each qcp.log')
 ap.add_argument('--vlen',type=int,choices=[128,256,512],action='append')
 a=ap.parse_args();assert a.jobs==32 and 0<a.qcp_timeout<=14400
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);root=toolchain_root()
 status=dict(command=sys.argv,jobs=a.jobs,qcp_timeout=a.qcp_timeout,scope='RVV generation only; no full kernel proof',partial=True,proof_complete=False,library='intrinsics-v1.6.6',source_pins={str(p.relative_to(PKG)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [PKG/'proof/gen/rvv.py',PKG/'proof/coq/XtRvv/RvvState.v',PKG/'contracts/unified/SHA256SUMS']},conditions=['VEKTO-C-031','VEKTO-C-024'],profiles=[],rc=1)
 def save():(d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 def run(cmd,sub,tag,seconds=600):
  cmd=['prlimit','--as=34359738368','--','timeout','--kill-after=5',str(seconds),*map(str,cmd)];t=time.monotonic()
  with (sub/(tag+'.log')).open('w') as log:
   r=subprocess.run(cmd,cwd=PKG,stdout=log,stderr=subprocess.STDOUT,text=True)
  return dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3))
 save()
 r=run([sys.executable,PKG/'proof/check_strategies.py','--jobs','32','--run-dir',d/'strategies'],d,'strategies',1800)
 status['strategy_check']=r;save()
 if r['rc']!=3:return 1
 def profile(v):
  sub=d/str(v);sub.mkdir();record=dict(vlen=v,rc=1,steps=[])
  commands=[([sys.executable,PKG/'proof/gen/rvv.py',str(v),sub/'rvv.c'],'generate',600),
   (['gcc','-E','-P','-CC','-nostdinc',sub/'rvv.c','-o',sub/'rvv.i'],'cpp',600),
   ([root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc',*([] if a.exec_info else ['--no-exec-info']),'--input-file='+str(sub/'rvv.i'),'--coq-output-dir='+str(sub/'qcp'),'--coq-logic-path=Rvv'+str(v),'-slp',PKG/'proof/lib','ArrayStrategies'],'qcp',a.qcp_timeout),
   ([sys.executable,PKG/'proof/lib/scan_goal.py',sub/'qcp/rvv_goal.v'],'b1',600)]
  for cmd,tag,seconds in commands:
   r=run(cmd,sub,tag,seconds);record['steps'].append(r);(sub/'status.json').write_text(json.dumps(record,indent=2)+'\n')
   if r['rc']:break
   if tag=='generate':
    assert '4*xt_nin(BW,BH,IS)<=9223372036854775807' in (sub/'rvv.c').read_text(), 'Missing C-031 input object span'
  else:
   import re
   text=(sub/'qcp/rvv_goal.v').read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',text)
   assert fields and all(x==y for x,y in fields)
   record.update(rc=3,generated_fields=len(fields))
  (sub/'status.json').write_text(json.dumps(record,indent=2)+'\n');return record
 with ThreadPoolExecutor(max_workers=a.jobs) as pool:
  for f in as_completed([pool.submit(profile,v) for v in a.vlen or [128,256,512]]):
   try:status['profiles'].append(f.result())
   except Exception as e:status['profiles'].append(dict(rc=1,error=str(e)))
   save()
 if status['profiles'] and all(p['rc']==3 for p in status['profiles']):status['rc']=3
 save();print(json.dumps(status,indent=2));return status['rc']
if __name__=='__main__':raise SystemExit(main())
