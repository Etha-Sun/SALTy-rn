#!/usr/bin/env python3
"""Execute frozen kernels and compare every stored bit; this is not a proof gate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import re
import struct
import subprocess
import time

PKG = Path(__file__).resolve().parents[1]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--isa-tools', type=Path, required=True)
    ap.add_argument('--qemu72-dir', type=Path, help='directory with qemu-aarch64-static/qemu-riscv64-static (QEMU 7.2); omitted only in development')
    ap.add_argument('--lower-neon', type=Path)
    ap.add_argument('--lower-rvv', type=Path)
    args = ap.parse_args()
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=False)
    tools = args.isa_tools.resolve()
    # nanfree/a13: zig and QEMU 11.1.3 live under armtools; QEMU 7.2 comes from the shared archive copy.
    qemus = []
    if args.qemu72_dir:
        q72 = args.qemu72_dir.resolve()
        qemus.append(('72', q72/'qemu-aarch64-static', q72/'qemu-riscv64-static'))
    q11 = tools/'qemu-11.1.3-dl/x/usr/bin'
    qemus.append(('11', q11/'qemu-aarch64', q11/'qemu-riscv64'))
    os.environ['ZIG_GLOBAL_CACHE_DIR'] = str(rd/'zig-global-cache')
    os.environ['ZIG_LOCAL_CACHE_DIR'] = str(rd/'zig-local-cache')
    st = {'partial': True, 'whole_kernel_verified': False, 'commands': [], 'comparisons': {}}
    def run(label, cmd, output=None):
        cmd = ['timeout', '300', 'prlimit', '--as=8589934592', '--', *map(str, cmd)]
        start = time.monotonic()
        with (rd/(label+'.log')).open('wb') as log:
            with (rd/output).open('wb') if output else open(os.devnull, 'wb') as out:
                p = subprocess.run(cmd, stdout=out if output else log, stderr=log, cwd=PKG)
        st['commands'].append({'argv': cmd, 'cwd': str(PKG), 'rc': p.returncode,
                               'seconds': time.monotonic()-start,
                               'child_usage': list(resource.getrusage(resource.RUSAGE_CHILDREN))})
        (rd/'status.json').write_text(json.dumps(st, indent=2)+'\n')
        if p.returncode: raise RuntimeError(label)
    for side, target, flags in [('neon','aarch64-linux-musl',['-DNEON']),
                                 ('rvv','riscv64-linux-musl',['-mcpu=baseline+v'])]:
        run('build-'+side,[tools/'ziglang/zig','cc','-target',target,*flags,
                          '-O2','-static','-ffp-contract=off',PKG/'difftest/original.c','-o',rd/side])
    lowered = args.lower_neon is not None and args.lower_rvv is not None
    if lowered:
        import shutil
        harness=(PKG/'difftest/original.c').read_text()
        assert '#include "qcp_neon_ptr_ops.h"' in harness
        assert '#include "neon-body.c"' in harness
        assert '#define KERNEL test_neon' in harness and 'KERNEL(n * sizeof(float)' in harness
        assert not re.search(r'(?:#\s*define|\bvoid)\s+qcp_copy_',harness)
        native=rd/'native';native.mkdir()
        for side,src,header in [('neon',args.lower_neon,'qcp_neon_ptr_ops.h'),('rvv',args.lower_rvv,'qcp_rvv_ptr_ops.h')]:
            src=src.resolve();text=src.read_text();body=text[text.index('void test_'+side+'('):]
            (native/(side+'-body.c')).write_text(('#include "'+header+'"\n' if side=='rvv' else '')+body)
            shutil.copyfile(src.parent/header,native/header)
            if side=='neon':
                helper_calls=set(re.findall(r'\b(qcp_copy_\w+)\s*\(',body))
                assert helper_calls, 'lowered NEON must execute generated copy helpers'
                generated_header=(native/header).read_text()
                for helper in helper_calls:
                    assert (re.search(r'\b'+re.escape(helper)+r'\s*\([^;]*\)\s*\{',generated_header)
                        or re.search(r'^#define\s+'+re.escape(helper)+r'\([^\n]*\*\(d\)\s*=\s*\*\(s\)',generated_header,re.M))
                    assert not re.search(r'(?:#\s*define|\bvoid)\s+'+re.escape(helper)+r'\b',body)
                st['copy_body_checks']={'header_included':True,'kernel_called':True,
                    'no_redefinition':True,'generated_helpers':sorted(helper_calls)}
            target='aarch64-linux-musl' if side=='neon' else 'riscv64-linux-musl'
            flags=['-DNEON','-DQCP_XC_ALIASCHECK'] if side=='neon' else ['-mcpu=baseline+v']
            run('build-lowered-'+side,[tools/'ziglang/zig','cc','-target',target,*flags,
                '-DLOWERED','-I',native,'-O2','-static','-ffp-contract=off',PKG/'difftest/original.c','-o',rd/('lowered-'+side)])
    for ver,qa,qr in qemus:
        run('neon-'+ver,[qa,rd/'neon'],'neon-'+ver+'.bin')
        if lowered:
            run('lowered-neon-'+ver,[qa,rd/'lowered-neon'],'lowered-neon-'+ver+'.bin')
            assert (rd/('neon-'+ver+'.bin')).read_bytes()==(rd/('lowered-neon-'+ver+'.bin')).read_bytes()
    a=(rd/('neon-'+qemus[0][0]+'.bin')).read_bytes()
    for ver,qa,qr in qemus[1:]:assert (rd/('neon-'+ver+'.bin')).read_bytes()==a,'QEMU versions disagree (neon)'
    st['qemu_versions']=[v for v,_,_ in qemus]
    pool=[0,0x80000000,0x3f800000,0xbf800000,0x3e800000,0xbe800000,1,0x80000001,
          0x007fffff,0x807fffff,0x00800000,0x80800000,0x7f7fffff,0xff7fffff,
          0x7f800000,0xff800000,0x7fc12345,0xffc12345,0x7f812345,0xff812345]
    def nan(x): return (x&0x7fffffff)>0x7f800000
    for vlen in [128,256,512]:
        label='rvv-'+str(vlen)
        for ver,qa,qr in qemus:
            run(label+'-'+ver,[qr,'-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',rd/'rvv'],label+'-'+ver+'.bin')
            if lowered:
                run('lowered-'+label+'-'+ver,[qr,'-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',rd/'lowered-rvv'],'lowered-'+label+'-'+ver+'.bin')
                assert (rd/(label+'-'+ver+'.bin')).read_bytes()==(rd/('lowered-'+label+'-'+ver+'.bin')).read_bytes()
        b=(rd/(label+'-'+qemus[0][0]+'.bin')).read_bytes()
        for ver,qa,qr in qemus[1:]:assert (rd/(label+'-'+ver+'.bin')).read_bytes()==b,'QEMU versions disagree (rvv)'
        assert len(a)==len(b)
        pos=0; mismatches=0; outside_nan=0; first=[]; seed=0x1234abcd
        for slope in pool:
            for n in range(1,1026):
                inputs=[]
                for i in range(n+4):
                    seed=(seed*1664525+1013904223)&0xffffffff
                    inputs.append(pool[(i+n)%20] if i<40 else seed)
                for i in range(n+1):
                    x,=struct.unpack_from('<I',a,pos); y,=struct.unpack_from('<I',b,pos); pos+=4
                    if i==n: assert x==y==0x4badcafe, 'store extent mismatch'
                    if x!=y:
                        mismatches+=1
                        if not (nan(x) and nan(y)): outside_nan+=1
                        if len(first)<10: first.append(dict(n=n,lane=i,slope=hex(slope),input=hex(inputs[i]),neon=hex(x),rvv=hex(y)))
        assert pos==len(a)
        st['comparisons'][str(vlen)]={'cases':20*1025,'output_lanes':20*1025*1026//2,
            'bit_mismatches':mismatches,'mismatches_other_than_both_nan':outside_nan,'first':first,
            'neon_sha256':hashlib.sha256(a).hexdigest(),'rvv_sha256':hashlib.sha256(b).hexdigest()}
        (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    st['differential_tests_completed']=True
    st['original_lowered_bit_exact']=lowered
    st['generated_copy_body_executed']=lowered
    (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    print(json.dumps(st['comparisons'],indent=2))

if __name__=='__main__': main()
