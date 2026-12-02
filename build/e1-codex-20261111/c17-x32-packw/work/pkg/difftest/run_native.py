#!/usr/bin/env python3
"""Native bodies only, including the approved strided-store repair.

No stale lowered repair is executed. Finite evidence, never a QCP success.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run as dt


def run(rd, jobs):
    assert jobs == 32
    rd = Path(rd).resolve()
    rd.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),
               ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    driver = (dt.PKG/'difftest/driver.c').read_text()
    # Extend the established harness past the largest e32m2 VLMAX (32).
    driver = driver.replace('weights[1024]', 'weights[4096]')
    driver = driver.replace('g*nc*kc<=1024', 'g*nc*kc<=4096')
    driver = driver.replace('1,2,3,7,8,9,16,17,32,33',
                            '1,2,3,7,8,9,16,17,32,33,63,64,65')
    driver = driver.replace('ki<10', 'ki<13')
    # Paths resolve against the package, so this also works after relocation.
    driver = driver.replace('"../', '"'+str(dt.PKG)+'/')
    (rd/'driver.c').write_text(driver)
    flags = ['-O2', '-ffp-contract=off', '-static', '-I',
             str(dt.ROOT/'benchmark/XNNPACK')]
    variants = {
        'neon': ('aarch64-linux-musl', ['-DNEON=1']),
        'rvv': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v']),
        'fixed': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v', '-DFIXED=1']),
    }
    def build(item):
        name, (target, extra) = item
        return dt.execute([dt.T/'ziglang/zig', 'cc', '-target', target,
                           *extra, *flags, rd/'driver.c', '-o', rd/name],
                          rd, 'build-'+name, env=env)
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        builds = list(pool.map(build, variants.items()))
    # Compile exactly the same repaired C body to inspect inlining and stores.
    asm = dt.execute([dt.T/'ziglang/zig', 'cc', '-target', 'riscv64-linux-musl',
                      '-mcpu=baseline_rv64+v', '-DFIXED=1', *flags,
                      '-S', rd/'driver.c', '-o', rd/'fixed.s'],
                     rd, 'assembly-fixed', env=env)
    assembly = (rd/'fixed.s').read_text()
    assert 'vsse32.v' in assembly and 'vsseg2e32.v' in assembly
    # MSG-08b approved direct stores: no user helper should remain in source.
    assert 'packw_store_single' not in (dt.PKG/'variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c').read_text()
    import re
    assert not re.search(r'^packw_store_single:|\b(?:call|tail)\s+packw_store_single',
                         assembly, re.M)
    cases = [(g,nc,kc,eb,bias,fill)
             for g in (1,2,3) for nc in (1,2,3,4,5,8,9)
             for kc in (1,2,3,7,8,9,16,17,32,33,63,64,65)
             for eb in (0,1,3) for bias in (0,1) for fill in (0,0xdeadbeef)]
    expected = {}
    for side in ('neon','rvv'):
        expected[side] = b''.join(struct.pack('<%dI'%len(o),*o)
            for o in (dt.oracle(c,side) for c in cases))
    configs = {}
    for version in ('72','11'):
        qa = dt.T/'qemu-aarch64-static' if version=='72' else dt.T/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
        qr = dt.T/'qemu-riscv64-static' if version=='72' else dt.T/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
        configs['neon-'+version] = ('neon',[qa,rd/'neon'])
        for vlen in (128,256,512):
            cpu = f'rv64,v=true,vlen={vlen},vext_spec=v1.0'
            for variant, side in [('rvv','rvv'),('fixed','neon')]:
                configs[f'{variant}-{vlen}-{version}'] = (side,[qr,'-cpu',cpu,rd/variant])
                if version=='72':
                    configs[f'{variant}-{vlen}-{version}-ta1'] = (side,[qr,'-cpu',cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true',rd/variant])
    def simulate(item):
        name,(side,cmd) = item
        with (rd/(name+'.bin')).open('wb') as out:
            record = dt.execute(cmd,rd,name,stdout=out,timeout=180)
        data = (rd/(name+'.bin')).read_bytes()
        assert data==expected[side], name
        return name,dict(oracle=side,cases=len(cases),bytes=len(data),
                         sha256=hashlib.sha256(data).hexdigest(),command=record)
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = dict(pool.map(simulate,configs.items()))
    record = dict(jobs=jobs,whole_kernel_proved=False,native_bodies_only=True,
                  cases_per_config=len(cases),configs=results,builds=builds,
                  original_differing_cases=sum(dt.oracle(c,'neon')!=dt.oracle(c,'rvv') for c in cases),
                  assembly=dict(command=asm,user_helper_present=False,
                                vector_strided_store=True,full_pair_segment_store=True),
                  pins={str(p.relative_to(dt.PKG)):hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in [dt.PKG/'impl/x32-packw-gemm-goi.A-neon.c',
                                  dt.PKG/'impl/x32-packw-gemm-goi.Bopt-rvv.c',
                                  dt.PKG/'variants/x32-packw-gemm-goi.Bopt_fixed-rvv.c',
                                  dt.PKG/'variants/Bopt_fixed-padding.patch']})
    (rd/'result.json').write_text(json.dumps(record,indent=2)+'\n')
    return record


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,default=32)
    ap.add_argument('--run-dir',required=True)
    args=ap.parse_args()
    started=time.monotonic()
    result=run(args.run_dir,args.jobs)
    print(json.dumps(dict(configs=len(result['configs']),cases_per_config=result['cases_per_config'],
                         seconds=round(time.monotonic()-started,3),whole_kernel_proved=False)))
