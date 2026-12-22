#!/usr/bin/env python3
"""Run frozen original kernels and generated RVV copy bodies on QEMU."""
import argparse, concurrent.futures, hashlib, json, os, resource, subprocess, sys, time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--lowered',type=Path);p.add_argument('--lowered-neon',type=Path);p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
root=a.root.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
pkg=Path(__file__).resolve().parents[1];tools=Path(os.environ['VEKTO_ARM_TOOLS'])
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
status=dict(partial=True,whole_kernel_verified=False,argv=sys.argv,commands=[],jobs=a.jobs)
start=time.monotonic()
def run(label,argv):
 cmd=['timeout','300','prlimit','--as=34359738368','--',*map(str,argv)];t=time.monotonic()
 r=subprocess.run(cmd,env=env,capture_output=True)
 (out/(label+'.out')).write_bytes(r.stdout);(out/(label+'.err')).write_bytes(r.stderr)
 status['commands'].append(dict(label=label,argv=cmd,rc=r.returncode,seconds=time.monotonic()-t))
 if r.returncode:raise RuntimeError(label+': '+str(r.returncode))
 return out/(label+'.out')
def nan(x):return (x&0x7fffffff)>0x7f800000
try:
 zig=tools/'ziglang/zig';source=pkg/'difftest/originals.c'
 variants=[('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]
 if a.lowered:
  low=a.lowered.resolve()
  variants.append(('rvv-lowered','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(low),'-DLOWERED_RVV_BODY="'+str(low/'f32-vdiv.Bopt-rvv.lowered.c')+'"']))
 if a.lowered_neon:
  nd=a.lowered_neon.resolve();text=(nd/'unit.normalized.c').read_text();body=text[text.index('void test_neon('):]
  (out/'neon-body.c').write_text(body)
  assert '#define qcp_copy_' not in source.read_text()
  variants.append(('neon-lowered','aarch64-linux-musl',['-DQCP_XC_ALIASCHECK','-DLOWERED_NEON_BODY="'+str(out/'neon-body.c')+'"','-DLOWERED_NEON_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"']))
 for name,target,extra in variants:
  run('build-'+name,[zig,'cc','-target',target,*extra,'-O2','-ffp-contract=off','-fno-fast-math','-static',source,'-o',out/name])
 scenarios=[]
 for ver,qd in [('72',Path(os.environ['VEKTO_QEMU72'])),('11',tools/'qemu-11.1.3-dl/x/usr/bin')]:
  suffix='-static' if ver=='72' else ''
  for name,target,_ in variants:
   if target=='aarch64-linux-musl':scenarios.append((name+'-'+ver,[qd/('qemu-aarch64'+suffix),out/name]))
  for vl in [128,256,512]:
   for name,target,_ in variants:
    if target!='riscv64-linux-musl':continue
    scenarios.append((f'{name}-{vl}-{ver}',[qd/('qemu-riscv64'+suffix),'-cpu',f'rv64,v=true,vlen={vl},vext_spec=v1.0',out/name]))
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  results=list(pool.map(lambda x:run(*x),scenarios))
 ref=results[0].read_text().splitlines();stats={};examples={}
 # C-level non-vacuity: the harness inputs cover NaN, Inf, 0/0, Inf/Inf and x/0 (no NaN-free restriction).
 def cls(x):
  e=(x>>23)&255;m=x&0x7fffff
  return 'nan' if e==255 and m else 'inf' if e==255 else 'zero' if e==0 and m==0 else 'fin'
 cover=dict(nan_input_lanes=0,nan_output_from_nan_input=0,nan_output_from_non_nan_input=0,zero_over_zero=0,inf_over_inf=0,finite_over_zero=0,inf_output_from_finite_over_zero=0)
 for x in ref:
  f=x.split();u,v,w=int(f[3],16),int(f[4],16),int(f[5],16);cu,cv,cw=cls(u),cls(v),cls(w)
  if 'nan' in (cu,cv):cover['nan_input_lanes']+=1
  if cw=='nan':cover['nan_output_from_nan_input' if 'nan' in (cu,cv) else 'nan_output_from_non_nan_input']+=1
  if cu=='zero' and cv=='zero':cover['zero_over_zero']+=1
  if cu=='inf' and cv=='inf':cover['inf_over_inf']+=1
  if cu=='fin' and cv=='zero':
   cover['finite_over_zero']+=1
   if cw=='inf':cover['inf_output_from_finite_over_zero']+=1
 assert all(v>0 for v in cover.values()),cover
 for path in results:
  lines=path.read_text().splitlines();assert len(lines)==len(ref)
  dif=0;conditional=0
  for x,y in zip(ref,lines):
   xx=x.split();yy=y.split();assert xx[:-1]==yy[:-1]
   u,v=int(xx[-1],16),int(yy[-1],16)
   if u!=v:
    dif+=1;examples.setdefault(path.stem,dict(neon=x,other=y))
    if not(nan(u) and nan(v)):conditional+=1
  assert conditional==0,(path,conditional)
  stats[path.stem]=dict(bit_differences=dif,non_nan_output_differences=conditional,lanes=len(lines))
 if a.lowered_neon:
  for ver in ['72','11']:assert(out/f'neon-{ver}.out').read_bytes()==(out/f'neon-lowered-{ver}.out').read_bytes()
 # Original/lowered equality is bit-exact, including NaN.
 if a.lowered:
  for vl in [128,256,512]:
   for ver in ['72','11']:
    assert (out/f'rvv-{vl}-{ver}.out').read_bytes()==(out/f'rvv-lowered-{vl}-{ver}.out').read_bytes()
 status.update(rc=0,regression_passed=True,input_coverage=cover,originals_bit_equivalent=all(s['bit_differences']==0 for s in stats.values()),stats=stats,counterexamples=examples,
  tool_sha256={str(t):hashlib.sha256(t.read_bytes()).hexdigest() for t in {zig,*[Path(c[1][0]) for c in scenarios]}},
  source_sha256={str(f.relative_to(pkg)):hashlib.sha256(f.read_bytes()).hexdigest() for f in [source,*sorted((pkg/'impl').glob('*.c'))]})
except Exception as e:status.update(rc=1,error=str(e))
finally:
 status['seconds']=time.monotonic()-start;status['maxrss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
 (out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:v for k,v in status.items() if k in ['rc','error','seconds','originals_bit_equivalent']}));sys.exit(status['rc'])
