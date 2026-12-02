#!/usr/bin/env python3
"""Run the packaged lowering tool; only parser configuration is resolved here."""
from paths import PKG,TOOLS
from pathlib import Path
import json,subprocess,sys,os,time,shlex
rd=Path(sys.argv[1]).resolve();rd.mkdir(parents=True,exist_ok=True)
cfg=json.loads((PKG/'tools-vendor/config-neon-xc.json').read_text())
cfg['clang']=[str(TOOLS/'ziglang/zig'),'clang']
cfg['clang_resource_include']=str(TOOLS/'ziglang/lib/include')
for name,isa in cfg['isa'].items():
    arch='aarch64' if name=='neon' else 'riscv64'
    isa['libc_includes']=[str(TOOLS/f'ziglang/lib/libc/include/{arch}-linux-musl'),str(TOOLS/'ziglang/lib/libc/include/generic-musl'),str(TOOLS/'ziglang/lib/libc/include/any-linux-any')]
    isa['user_includes']=[str(PKG/'contracts'),str(PKG/'tools-vendor/stub-include')]
    if name=='rvv':
        isa['profiles']={'c33':['stdint.h','stddef.h','assert.h','riscv_vector.h',str(PKG/'contracts/runtime.h')]}
        isa['profile_order']=['c33']
cfg['user_includes']=[str(PKG/'contracts')]
cfg['profiles']=cfg['isa']['rvv']['profiles'];cfg['profile_order']=['c33']
config=rd/'config.json';config.write_text(json.dumps(cfg,indent=2))
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
records=[]
def run(cmd):
    cmd=list(map(str,cmd));t=time.monotonic()
    result=subprocess.run(['timeout','300','prlimit','--as='+str(8*2**30),'--',*map(str,cmd)],check=False,env=env)
    records.append(dict(argv=cmd,command_line=shlex.join(cmd),rc=result.returncode,wall_seconds=time.monotonic()-t,timeout_seconds=300,memory_gib=8))
    (rd/'status.json').write_text(json.dumps(dict(passed=False,commands=records),indent=2)+'\n')
    result.check_returncode()
run(['gcc','-E','-P','-CC','-nostdinc',PKG/'contracts/neon_unit.c','-o',rd/'neon.i'])
run([sys.executable,PKG/'tools-vendor/rvv_ptr_lower.py',rd/'neon.i','--isa','neon','--preprocessed','--config',config,'--entry','test_neon','--out-dir',rd/'neon'])
run([sys.executable,PKG/'tools-vendor/rvv_ptr_lower.py',PKG/'impl/qs8-f32-vcvt.Bopt-rvv.c','--isa','rvv','--config',config,'--entry','test_rvv','--out-dir',rd/'rvv'])

(rd/'status.json').write_text(json.dumps(dict(passed=True,commands=records),indent=2)+'\n')
