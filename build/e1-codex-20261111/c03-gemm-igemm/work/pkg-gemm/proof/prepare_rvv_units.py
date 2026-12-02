#!/usr/bin/env python3
"""Original Bopt GEMM, current contracts, arbitrary tails, explicit C-017b."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from rvv_borrow import borrow
from rvv_functional import build
from prepare_neon_units import tokens

P=Path(__file__).resolve().parents[1]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--do-while-normalise',action='store_true')
    ap.add_argument('--vl-context',action='store_true',help='Use the pinned MSG-41 proof-annotation repair')
    ap.add_argument('--supervisor-long',action='store_true')
    ap.add_argument('--lowering-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--vlen',type=int,choices=[128,256,512],default=128)
    ap.add_argument('--seconds',type=int,default=120)
    ap.add_argument('--memory-gib',type=int,choices=[64],default=64)
    ap.add_argument('--execute',action='store_true')
    ap.add_argument('--jobs',type=int,default=32)
    a=ap.parse_args();assert a.jobs==32 and 0<a.seconds<=86400 and (a.seconds<=7000 or a.supervisor_long)
    d=a.run_dir.resolve();d.mkdir(parents=True,exist_ok=False)
    st=dict(argv=[sys.executable,*sys.argv],jobs=32,vlen=a.vlen,rc=1,partial=True,
            formal_complete=False,manual_patch_unsigned=False,semantic_repairs_applied=False,
            qcp_executed=False)
    (d/'prepared-status.json').write_text(json.dumps(st,indent=2)+'\n')
    lowering=a.lowering_dir.resolve()
    entry=json.loads((lowering/'status.json').read_text())['kernels']['f32-gemm-minmax.Bopt-rvv']
    src=lowering/entry['output']
    assert hashlib.sha256(src.read_bytes()).hexdigest()==entry['lowered_sha256']
    shim=d/'shim';shim.mkdir();shutil.copyfile(src,shim/'kernel.c')
    lib=P/'vendor/intrinsics-v1.6.6'
    (shim/'qcp_rvv_ptr_ops.h').write_text('#include "'+str(lib/f'rvv/rvv_contracts_vlen{a.vlen}.h')+'"\n')
    (shim/'riscv_vector.h').write_text('/* All types and bodyless contracts come from the unified library. */\n')
    (shim/'stdint.h').write_text('typedef unsigned long long uintptr_t;\n')
    (shim/'stddef.h').write_text('#define NULL ((void*)0)\n')
    (shim/'assert.h').write_text('void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;\n#define assert(x) qcp_assert(x)\n')
    (d/'input.c').write_text('struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };\n#include "'+str(shim/'kernel.c')+'"\n')
    cmd=['gcc','-E','-P','-CC','-nostdinc','-I'+str(shim),str(d/'input.c'),'-o',str(d/'preprocessed.c')]
    r=subprocess.run(cmd,capture_output=True,text=True,timeout=30)
    (d/'cpp.log').write_text(r.stdout+r.stderr);assert r.returncode==0
    s=(d/'preprocessed.c').read_text();original=tokens(s)
    spec=(P/'spec.c').read_text().replace('VEKTO_CAP2',str(a.vlen//16)).replace('VEKTO_CAP4',str(a.vlen//8))
    public=re.search(r'void test_rvv\s*\(.*?(/\*@ With .*?\*/)',spec,re.S)[1]
    marker='void test_rvv(';pos=s.index('\n{',s.index(marker));s=s[:pos]+'\n'+public+s[pos:]
    ext=re.search(r'/\*@ Import Coq Require Import C03Gemm.KernelSpec.*?\*/\s*/\*@ Extern Coq.*?\*/',spec,re.S)[0]
    s=s.replace(marker,ext+'\n'+marker,1)
    s=re.sub(r'(__riscv_vsetvl_e32m([24])\([^;]*?\))\s*;',lambda m:m[1]+' /*@ where vf=vf'+m[2]+' */;',s)
    assert tokens(s)==original
    s,borrow_audit=borrow(s)
    stage=d/'borrowed';stage.mkdir();(stage/'unit.c').write_text(s)
    assert bool(entry.get('do_while_normalise',False))==a.do_while_normalise
    s,functional_audit=build(stage,a.vlen,a.do_while_normalise,a.vl_context)
    assert tokens(s)==original
    (d/'unit.c').write_text(s)
    if a.do_while_normalise:
        target_file=P/('proof/gemm-vl-context-generation-targets.json'if a.vl_context else'proof/gemm-r58-generation-targets.json')
        target_manifest=json.loads(target_file.read_text())
        if a.vl_context:
            assert hashlib.sha256((P/target_manifest['generator_source']).read_bytes()).hexdigest()==target_manifest['generator_sha256']
        target=target_manifest['targets'][str(a.vlen)];assert hashlib.sha256((d/'unit.c').read_bytes()).hexdigest()==target['unit_sha256']and entry['lowered_sha256']==target['source_lowered_sha256']
    memory=d/'strategies';memory.mkdir()
    neon=d/'neon-strategies';neon.mkdir()
    for source,target in [(P/'proof/strategies',memory),(lib/'neon/strategies',neon)]:
        for f in source.iterdir():
            if f.suffix in ['.h','.strategies']:shutil.copyfile(f,target/f.name)
    env=json.loads((P/'environment.json').read_text())
    qcp=['/usr/bin/time','-v','/usr/bin/prlimit','--as=68719476736','--',
         '/usr/bin/timeout','--kill-after=10',str(a.seconds),env['env_exec'],'qcp',
         '--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096',
         '--input-file='+str(d/'unit.c'),'--coq-output-dir='+str(d/'goal'),
         '--coq-logic-path=C03GemmRvv'+str(a.vlen),'-slp',str(memory),'C03Memory',
         '-slp',str(neon),'neon_array']
    st.update(rc=3,borrow=borrow_audit,functional=functional_audit,cpp_argv=cmd,qcp_argv=qcp,
        C_tokens_unchanged=True,do_while_normalise=a.do_while_normalise,vl_context_repair=a.vl_context,qcp_memory_bytes=a.memory_gib*1024**3,source_lowered_sha256=entry['lowered_sha256'],
        unit_sha256=hashlib.sha256((d/'unit.c').read_bytes()).hexdigest())
    (d/'prepared-status.json').write_text(json.dumps(st,indent=2)+'\n')
    if not a.execute:return 3
    st['qcp_executed']=True;start=time.monotonic()
    (d/'execution-status.json').write_text(json.dumps(dict(st,running=True),indent=2)+'\n')
    try:
        with (d/'qcp.stdout').open('w')as o,(d/'qcp.stderr').open('w')as e:
            result=subprocess.run(qcp,stdout=o,stderr=e,timeout=a.seconds+30)
        st['qcp_rc']=result.returncode
    except subprocess.TimeoutExpired:st['qcp_rc']=124
    finally:
        st.update(running=False,seconds=time.monotonic()-start,rc=3 if st.get('qcp_rc')==0 else 1)
        (d/'generation-status.json').write_text(json.dumps(st,indent=2)+'\n')
    print('qcp_rc',st.get('qcp_rc'),'seconds',st['seconds']);return st['rc']


if __name__=='__main__':sys.exit(main())
