#!/usr/bin/env python3
import argparse,hashlib,json,os,resource,subprocess,sys,time,concurrent.futures
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);T=R/'research/sol-pipeline-comparison-20261030/tools'
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=8);a.add_argument('--run-dir',required=True);a.add_argument('--lowered-neon');a.add_argument('--lowered-rvv');args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);rec=[]
def run(label,cmd,expected=0):
 cmd=list(map(str,cmd));start=time.monotonic()
 try:
  r=subprocess.run(cmd,capture_output=True,text=True,timeout=600,env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(D/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(D/'zig-local')));rc=r.returncode;out=r.stdout+r.stderr
 except subprocess.TimeoutExpired as e:rc=124;out=str(e)
 (D/(label+'.log')).write_text(out)
 rec.append(dict(label=label,command=cmd,rc=rc,seconds=time.monotonic()-start))
 if rc!=expected:raise RuntimeError(label+': '+out[-1500:])
 return out
error=None
try:
 flags=['-O2','-DNDEBUG','-static','-ffp-contract=off']
 for side,target in [('neon','aarch64-linux-musl'),('rvv','riscv64-linux-musl')]:
  run('compile-'+side,[T/'ziglang/zig','cc','-target',target,*(['-mcpu=baseline+v']if side=='rvv'else[]),*flags,*(['-DQCP_XC_ALIASCHECK','-DRSUM_KERNEL="'+str(Path(args.lowered_neon if side=='neon' else args.lowered_rvv).resolve())+'"'] if args.lowered_neon and args.lowered_rvv else []),P/'proof/difftest.c','-o',D/side])
 baseline=run('neon',[T/'qemu-aarch64-static',D/'neon'])
 q11=T/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
 tasks=[]
 with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
  for q,label in [(T/'qemu-riscv64-static','q7'),(q11,'q11')]:
   for v in (128,256,512):
    tasks.append(pool.submit(run,f'{label}-rvv-{v}',[q,'-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',D/'rvv']))
  for f in tasks:
   result=f.result();assert baseline.strip() in result,result
 assert 'PASS cases=' in baseline
 run('compile-negative',[T/'ziglang/zig','cc','-target','aarch64-linux-musl',*flags,'-DRSUM_NEGATIVE',P/'proof/difftest.c','-o',D/'negative'])
 negative=run('negative',[T/'qemu-aarch64-static',D/'negative'],expected=1)
 assert negative.startswith('FAIL '),negative
except Exception as e:error=str(e)
status=dict(command=[sys.executable,*sys.argv],records=sorted(rec,key=lambda x:x['label']),difftest_passed=error is None,partial=True,whole_kernel_verified=False,rc=1 if error else 3,error=error,resource=resource.getrusage(resource.RUSAGE_CHILDREN)._asdict() if hasattr(resource.getrusage(resource.RUSAGE_CHILDREN),'_asdict') else dict(maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),source_sha256={str(p.relative_to(P)):hashlib.sha256(p.read_bytes()).hexdigest() for p in (P/'impl').glob('*.c')})
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps(dict(rc=status['rc'],error=error),indent=2));sys.exit(status['rc'])
