#!/usr/bin/env python3
"""Compile frozen kernels and replay on ISA emulators; retain every command."""
from pathlib import Path
import subprocess, json, os, sys, hashlib, time, resource
P=Path(__file__).resolve().parents[1]
R=Path(os.environ['VEKTO_ROOT']) if 'VEKTO_ROOT' in os.environ else next(p for p in P.parents if (p/'.local/qcp/env-exec.sh').exists())
T=R/'research/sol-pipeline-comparison-20261030/tools'
out=Path(sys.argv[1]).resolve(); out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
s=dict(partial=True,passed=False,commands=[],runs=[])
def run(label,cmd):
 t=time.monotonic(); p=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,env=env,timeout=180)
 (out/(label+'.log')).write_text(p.stdout+p.stderr)
 s['commands'].append(dict(argv=list(map(str,cmd)),rc=p.returncode,seconds=time.monotonic()-t,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
 assert p.returncode==0,(label,p.stderr[-2000:]); return p.stdout
try:
 for arch,target,flags in [('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v'])]:
  src=P/'impl'/('f32-vmax.A-neon.c' if arch=='neon' else 'f32-vmax.Bopt-rvv.c'); binary=out/(arch+'.elf')
  run(arch+'-compile',[T/'ziglang/zig','cc','-target',target,*flags,'-O3','-UNDEBUG','-fno-fast-math','-ffp-contract=off','-static','-include',P/'difftest/prelude.h',src,P/'difftest/harness.c','-o',binary])
  for vl in ([None] if arch=='neon' else [128,256,512]):
   label=arch+str(vl or '')
   cmd=[T/('qemu-aarch64-static' if arch=='neon' else 'qemu-riscv64-static'),'-cpu',('max' if vl is None else f'rv64,v=true,vlen={vl},elen=64,vext_spec=v1.0'),binary]
   txt=run(label,cmd); rows=[json.loads(x) for x in txt.splitlines()]
   assert len(rows)==60 and all(x['uniform'] and x['output_frame'] for x in rows)
   for x in rows:
    u=int(x['output'],16); nan=(u&0x7fffffff)>0x7f800000
    if x['case'] in ['left_qnan','right_qnan']: assert nan if arch=='neon' else u==0x3f800000
    elif x['case']=='both_qnan': assert nan
    else: assert u==0x40000000
   s['runs'].append(dict(arch=arch,vlen=vl,cases=len(rows),source_sha256=hashlib.sha256(src.read_bytes()).hexdigest()))
 s.update(passed=True,partial=False,original_counterexample_reproduced=True,whole_kernel_verified=False)
finally:
 (out/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print('Original NaN counterexample reproduced: NEON and RVV VLEN128/256/512, 60 cases each.')
