#!/usr/bin/env python3
import argparse,pathlib,subprocess,concurrent.futures,time,json,resource
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--library',type=pathlib.Path);p.add_argument('--units',type=pathlib.Path,required=True);p.add_argument('--out-name',default='qcp');p.add_argument('--jobs',type=int,default=8);p.add_argument('--isas',nargs='+',default=['rvv128','rvv256','rvv512']);a=p.parse_args()
root=a.repo.resolve();lib=(a.library or root/'build/e2e3-workers-20261106/intrinsics-v1.7.6').resolve();pkg=pathlib.Path(__file__).resolve().parents[1];commands=[]
def one(isa):
 d=a.units.resolve()/isa;flat=d/'flat'
 flat.mkdir(exist_ok=True);out=d/a.out_name;out.mkdir(exist_ok=False)
 def command(label,argv,mem):
  cmd=['timeout','300','prlimit',f'--as={mem*2**30}','--',*map(str,argv)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True)
  (d/(a.out_name+'-'+label+'.log')).write_text(r.stdout+r.stderr)
  commands.append({'isa':isa,'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'maxrss_children_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
  assert r.returncode==0,(isa,label)
 command('cpp',['gcc','-E','-P','-CC','-nostdinc',d/'kernel.c','-o',flat/'kernel.c'],32)
 command('symbolic',[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(flat/'kernel.c'),'--coq-output-dir='+str(out),'--coq-logic-path='+('C30Neon' if isa=='neon' else ('C30Spec'+isa[4:] if isa.startswith('spec') else 'C30Rvv'+isa[3:])),'-slp',pkg/'proof/strategies','C30Strategies',*(['-slp',lib/'neon/strategies','u8_mixed'] if isa=='neon' else [])],64)
try:
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
  for r in ex.map(one,a.isas):pass
finally:(a.units/(a.out_name+'-status.json')).write_text(json.dumps({'jobs':a.jobs,'proof_complete':False,'commands':commands},indent=2)+'\n')
