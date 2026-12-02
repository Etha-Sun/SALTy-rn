import argparse,concurrent.futures,json,subprocess,sys
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False);P=Path(__file__).resolve().parent
def one(v):
 d=R/str(v);d.mkdir();s=d/'source';commands=[]
 for cmd in ([sys.executable,str(P/'gen_bopt.py'),str(v),str(s)],['gcc','-E','-P','-CC','-nostdinc',str(s/'bopt.c'),'-o',str(s/'bopt.i')],[sys.executable,str(P/'run_qcp.py'),'--input',str(s/'bopt.i'),'--run-dir',str(d/'out'),'--namespace',f'Bopt{v}']):
  r=subprocess.run(cmd,capture_output=True,text=True);commands.append(dict(command=cmd,rc=r.returncode,output=r.stdout+r.stderr));
  if r.returncode:break
 (d/'status.json').write_text(json.dumps(dict(jobs=a.jobs,commands=commands,whole_kernel_verified=False),indent=2)+'\n');print(v,commands[-1]['rc'],flush=True);return commands[-1]['rc']
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:rcs=list(ex.map(one,[128,256,512]))
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=max(rcs),scope='generation-only',whole_kernel_verified=False),indent=2)+'\n')
raise SystemExit(max(rcs))
