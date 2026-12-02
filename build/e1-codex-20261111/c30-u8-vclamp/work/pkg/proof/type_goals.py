#!/usr/bin/env python3
import argparse,pathlib,subprocess,os,json,time,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--libs',type=pathlib.Path,required=True);p.add_argument('--units',type=pathlib.Path,required=True);p.add_argument('--isas',nargs='+',default=['neon','rvv128','rvv256','rvv512']);p.add_argument('--jobs',type=int,default=8);p.add_argument('--label',default='typed');a=p.parse_args()
pkg=pathlib.Path(__file__).resolve().parents[1];commands=[]
def one(isa):
 d=a.units.resolve()/isa;flags=[]
 for ns in ['VektoRvv','NeonLib','C30','C30Strategies','u8_mixed']:flags+=['-Q',str(a.libs.resolve()/ns),ns]
 flags+=['-Q',str(d/'qcp'),'C30Neon' if isa=='neon' else ('C30Spec'+isa[4:] if isa.startswith('spec') else 'C30Rvv'+isa[3:]),'-Q',str(d/'layout'),'C30Layout'+isa]
 for name,f in [(n,f) for n,f in [('layout',d/'layout/Layout.v'),('goal',d/'qcp/kernel_goal.v')] if f.exists()]:
  cmd=['timeout','300','prlimit','--as=34359738368','--','python3',str(pkg/'proof/coqc.py'),*flags,str(f)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=dict(os.environ,VEKTO_REPO_ROOT=str(a.repo.resolve())))
  log=d/(a.label+'-'+name+'.log');log.write_text(r.stdout+r.stderr);commands.append({'isa':isa,'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'log':str(log)})
  assert r.returncode==0,(isa,name)
try:
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
  for x in ex.map(one,a.isas):pass
finally:(a.units/(a.label+'-status.json')).write_text(json.dumps({'proof_complete':False,'commands':commands},indent=2)+'\n')
