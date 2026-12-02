#!/usr/bin/env python3
"""Compile kernel-specific helper models; this is not a kernel certificate."""
import argparse,hashlib,json,os,shutil,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',required=True,type=int);ap.add_argument('--run-dir',required=True,type=Path);a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 for n in ['NeonLib','XtRvv']:(d/n).mkdir()
 shutil.copyfile(PKG/'contracts/unified/neon/NeonLib.v',d/'NeonLib/NeonLib.v')
 modules=['NeonModel','ObjectWindow','HelperFacts','Bits','Arith','Geometry','Memory','Phases','StoreTactics','EntryTactics','WordValues','GridPhase','TileValues','RowTactics','ByteBridge','TailValues']
 for n in modules:shutil.copyfile(PKG/f'proof/coq/XtRvv/{n}.v',d/f'XtRvv/{n}.v')
 root=toolchain_root();f=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];f[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv']:f+=['-Q',str(d/n),n]
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH'];s=dict(command=sys.argv,jobs=a.jobs,scope='Helper models only; not kernel closure',rc=1,steps=[])
 for p in [d/'NeonLib/NeonLib.v',*[d/f'XtRvv/{n}.v' for n in modules]]:
  cmd=['prlimit','--as=17179869184','--','timeout','600',*f,str(p)];t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True);(d/(p.stem+'.log')).write_text(r.stdout+r.stderr);s['steps'].append(dict(name=p.stem,command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3),sha256=hashlib.sha256(p.read_bytes()).hexdigest()));(d/'status.json').write_text(json.dumps(s,indent=2)+'\n')
  if r.returncode:break
 else:s['rc']=3
 (d/'status.json').write_text(json.dumps(s,indent=2)+'\n');print(json.dumps(dict(rc=s['rc'],steps=len(s['steps']))));return s['rc']
if __name__=='__main__':raise SystemExit(main())
