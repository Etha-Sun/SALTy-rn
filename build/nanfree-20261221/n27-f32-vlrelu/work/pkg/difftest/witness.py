#!/usr/bin/env python3
"""Reproduce a one-lane NaN-bit discrepancy on unchanged frozen kernels."""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import time
PKG=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--isa-tools',type=Path,required=True);ap.add_argument('--qemu72-dir',type=Path);ap.add_argument('--run-dir',type=Path,required=True)
a=ap.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=False);tools=a.isa_tools.resolve()
qemus=[]
if a.qemu72_dir:qemus.append(('72',a.qemu72_dir.resolve()/'qemu-aarch64-static',a.qemu72_dir.resolve()/'qemu-riscv64-static'))
q11=tools/'qemu-11.1.3-dl/x/usr/bin';qemus.append(('11',q11/'qemu-aarch64',q11/'qemu-riscv64'))
os.environ['ZIG_GLOBAL_CACHE_DIR']=str(rd/'zig-cache');os.environ['ZIG_LOCAL_CACHE_DIR']=str(rd/'zig-local')
st={'partial':True,'whole_kernel_verified':False,'commands':[],'input':'0xffc12345','slope':'0x3e800000','batch':4}
def run(label,cmd):
    argv=['timeout','300','prlimit','--as=8589934592','--',*map(str,cmd)]
    t=time.monotonic();p=subprocess.run(argv,capture_output=True,text=True,cwd=PKG)
    (rd/(label+'.log')).write_text(p.stdout+p.stderr)
    st['commands'].append({'argv':argv,'cwd':str(PKG),'rc':p.returncode,'seconds':time.monotonic()-t,
                           'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN))})
    assert p.returncode==0,(label,p.stderr)
    return p.stdout.strip()
try:
    for side,target,flags in [('neon','aarch64-linux-musl',['-DNEON']),('rvv','riscv64-linux-musl',['-mcpu=baseline+v'])]:
        run('build-'+side,[tools/'ziglang/zig','cc','-target',target,*flags,'-DWITNESS','-O2','-static',
                          '-ffp-contract=off',PKG/'difftest/original.c','-o',rd/side])
    st['neon']={ver:run('neon-'+ver,[qa,rd/'neon']) for ver,qa,qr in qemus}
    st['rvv']={ver+'-'+str(v):run('rvv-'+ver+'-'+str(v),[qr,'-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',rd/'rvv']) for ver,qa,qr in qemus for v in [128,256,512]}
    st['qemu_versions']=[v for v,_,_ in qemus]
    assert set(st['neon'].values())=={'ffc12345'} and set(st['rvv'].values())=={'7fc00000'}
    st['counterexample_reproduced']=True
finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
print('NaN-bit counterexample reproduced on original kernels for VLEN 128/256/512')
