#!/usr/bin/env python3
"""Execute the generated copy bodies, comparing against original-kernel logs."""
from paths import PKG,TOOLS
import sys,subprocess,os,json,hashlib,shlex
from pathlib import Path
rd,lower,orig=map(lambda x:Path(x).resolve(),sys.argv[1:4])
assert not rd.exists() or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
status=dict(passed=False,commands=[],copy_bodies_executed=False)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
def run(cmd,label):
 cmd=['timeout','240','prlimit','--as='+str(8*2**30),'--',*map(str,cmd)]
 with (rd/(label+'.log')).open('w') as f:p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,env=env)
 status['commands'].append(dict(argv=cmd,command_line=shlex.join(cmd),rc=p.returncode));assert p.returncode==0,label
 return rd/(label+'.log')
try:
 body=(lower/'neon/neon.normalized.c').read_text();body=body[body.index('void test_neon('):]
 (rd/'neon-body.c').write_text(body)
 src=(PKG/'difftest/original.c').read_text()
 assert '#include LOWERED_NEON_OPS' in src and '#include LOWERED_RVV_BODY' in src
 assert '#define qcp_copy' not in src and '#define qcp_p_copy' not in src
 for isa in ['neon','rvv']:
  extra=['-DTEST_NEON','-DLOWERED_NEON_BODY="'+str(rd/'neon-body.c')+'"','-DLOWERED_NEON_OPS="'+str(lower/'neon/qcp_neon_ptr_ops.h')+'"'] if isa=='neon' else ['-mcpu=baseline+v','-I'+str(lower/'rvv'),'-DLOWERED_RVV_BODY="'+str(lower/'rvv/qu8-f32-vcvt.Bopt-rvv.lowered.c')+'"']
  run([TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl' if isa=='neon' else 'riscv64-linux-musl','-O2','-static','-ffp-contract=off','-fno-fast-math',*extra,PKG/'difftest/original.c','-o',rd/isa],'compile-'+isa)
 a=run([TOOLS/'qemu-aarch64-static',rd/'neon'],'neon')
 assert a.read_bytes()==(orig/'neon.log').read_bytes()
 for v in [128,256,512]:
  b=run([TOOLS/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0',rd/'rvv'],f'rvv-{v}')
  assert b.read_bytes()==(orig/f'rvv-{v}.log').read_bytes()
 status.update(passed=True,copy_bodies_executed=True,body_preserved_as_exact_substring=True)
finally:(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
