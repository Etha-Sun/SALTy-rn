#!/usr/bin/env python3
import argparse, concurrent.futures as cf, hashlib, json, os, subprocess, time
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from environment import repo_root
P=Path(__file__).resolve().parents[2]; W=P.parent; R=repo_root(P)
T=R/'research/sol-pipeline-comparison-20261030/tools'; Z=T/'ziglang/zig'
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);a.add_argument('--large',action='store_true');a.add_argument('--layout-large',action='store_true');a.add_argument('--neon-source');a.add_argument('--lowered-neon');a.add_argument('--lowered-rvv');args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(D/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(D/'zig-local'))
records=[]
def run(label,cmd,limit=180):
 t=time.monotonic()
 try:
  r=subprocess.run(list(map(str,cmd)),env=env,capture_output=True,text=True,timeout=limit)
  rc,so,se=r.returncode,r.stdout,r.stderr
 except subprocess.TimeoutExpired as e:rc,so,se=124,(e.stdout or b'').decode(),(e.stderr or b'').decode()
 (D/(label+'.log')).write_text(so+se)
 item=dict(label=label,command=list(map(str,cmd)),rc=rc,seconds=time.monotonic()-t,stdout=so)
 records.append(item);return item
base=[Z,'cc','-O2','-DNDEBUG','-ffp-contract=off','-static','-I'+str(R/'benchmark/XNNPACK'),'-I'+str(R/'tools/rvv_ptr_lower/stub-include')]
neon_extra=['-DQCP_XC_ALIASCHECK', '-DKERNEL_SOURCE="'+str(Path(args.lowered_neon).resolve())+'"'] if args.lowered_neon else []
if args.neon_source:
 assert not args.lowered_neon;neon_extra=['-DKERNEL_SOURCE=\"'+str(Path(args.neon_source).resolve())+'\"']
rvv_extra=['-DKERNEL_SOURCE="'+str(Path(args.lowered_rvv).resolve())+'"'] if args.lowered_rvv else []
cmds=[('compile-neon',base+['-target','aarch64-linux-musl','-DUSE_NEON',*neon_extra,P/'proof/difftest/kernel.c','-lm','-o',D/'neon']),('compile-rvv',base+['-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v+zvfh',*rvv_extra,P/'proof/difftest/kernel.c','-lm','-o',D/'rvv'])]
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex: comps=list(ex.map(lambda z:run(*z),cmds))
if all(x['rc']==0 for x in comps):
 cmds=[('neon',[T/'qemu-aarch64-static',D/'neon'])]
 for v in (128,256,512):
  for suffix,cpu in [('default',''),('ones',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
   cmds.append((f'rvv{v}-{suffix}',[T/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'+cpu,D/'rvv']))
 with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:results=list(ex.map(lambda z:run(*z),cmds))
 ok=all(x['rc']==0 for x in results) and len({x['stdout'] for x in results})==1
 if args.large or args.layout_large:
  # Domain-external diagnosis only: channels=16 avoids scalar C += UB.
  for side in ('neon','rvv'):
   cmd=([T/'qemu-aarch64-static'] if side=='neon' else [T/'qemu-riscv64-static','-cpu','rv64,v=true,vlen=128,elen=64,vext_spec=v1.0'])+[D/side,'2147483648']+(['layout'] if args.layout_large else [])
   if args.layout_large:cmd=['prlimit','--as=103079215104','--']+cmd
   run(('layout-' if args.layout_large else 'large-')+side,cmd,1800 if args.layout_large else 900)
else:ok=False
st=dict(scope=('Tool-lowered' if args.lowered_neon or args.lowered_rvv else 'Repair variant' if args.neon_source else 'Original')+' kernel finite QEMU differential tests; not formal equivalence',jobs=args.jobs,passed=ok,records=records,
 source_overrides={k:dict(path=str(Path(v).resolve()),sha256=hashlib.sha256(Path(v).read_bytes()).hexdigest()) for k,v in [('neon_source',args.neon_source),('lowered_neon',args.lowered_neon),('lowered_rvv',args.lowered_rvv)] if v},
 sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (P/'impl').glob('*.c')})
(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
for r in records: print(r['label'],r['rc'],r['stdout'].strip())
raise SystemExit(0 if ok else 1)
