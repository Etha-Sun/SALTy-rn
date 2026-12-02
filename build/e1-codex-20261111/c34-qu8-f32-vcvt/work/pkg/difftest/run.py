#!/usr/bin/env python3
"""Development-only original-kernel differential run. Never reports formal success."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import time

PKG = Path(__file__).resolve().parents[1]

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--repo', type=Path, required=True)
    ap.add_argument('--lower-rvv', type=Path, required=True)
    args = ap.parse_args()
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=True)
    assert not any(rd.iterdir())
    tools = args.repo.resolve()/'research/sol-pipeline-comparison-20261030/tools'
    status = dict(partial=True, passed=False, whole_kernel_verified=False,
                  argv=list(__import__('sys').argv), commands=[], comparisons=[])
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR='/tmp/c34-zig', ZIG_LOCAL_CACHE_DIR='/tmp/c34-zig')
    def run(label, argv, timeout=180):
        argv = ['timeout', str(timeout), 'prlimit', '--as='+str(32*2**30), '--', *map(str,argv)]
        t = time.monotonic()
        with (rd/(label+'.stdout')).open('w') as out, (rd/(label+'.stderr')).open('w') as err:
            p = subprocess.run(argv, stdout=out, stderr=err, env=env)
        status['commands'].append(dict(label=label,argv=argv,rc=p.returncode,
            seconds=time.monotonic()-t,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
        assert p.returncode==0, label
    try:
        common = [tools/'ziglang/zig','cc','-O2','-ffp-contract=off','-fno-fast-math','-static']
        run('build-neon',[*common,'-target','aarch64-linux-musl','-DNEON',PKG/'difftest/originals.c','-o',rd/'neon'])
        run('build-rvv',[*common,'-target','riscv64-linux-musl','-mcpu=baseline_rv64+v',
            '-DLOWERED','-I'+str(args.lower_rvv.resolve()),PKG/'difftest/originals.c','-o',rd/'rvv'])
        status['tools_sha256'] = {str(p):digest(p) for p in [tools/'ziglang/zig',tools/'qemu-aarch64-static',tools/'qemu-riscv64-static']}
        run('neon',[tools/'qemu-aarch64-static',rd/'neon'])
        baseline = (rd/'neon.stdout').read_text().splitlines()
        assert len(baseline)==90300
        for v in [128,256,512]:
            run('rvv'+str(v),[tools/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},vext_spec=v1.0',rd/'rvv'])
            actual = (rd/('rvv'+str(v)+'.stdout')).read_text().splitlines()
            assert len(actual)==len(baseline)
            counts = dict(cases=len(actual), valid_cases=0, valid_bit_mismatches=0,
                          valid_non_nan_mismatches=0, outside_c007_mismatches=0)
            witness = None
            for a,b in zip(baseline,actual):
                aa,bb=a.split(),b.split()
                assert aa[:4]==bb[:4]
                zp=int(aa[1])
                if 0<=zp<=255:
                    counts['valid_cases']+=1
                    for x,y in zip(aa[4:],bb[4:]):
                        if x!=y:
                            counts['valid_bit_mismatches']+=1
                            xx,yy=int(x,16),int(y,16)
                            if not ((xx&0x7fffffff)>0x7f800000 and (yy&0x7fffffff)>0x7f800000):
                                counts['valid_non_nan_mismatches']+=1
                elif a!=b:
                    counts['outside_c007_mismatches']+=1
                    if witness is None:
                        witness=dict(zero_point=zp,scale_bits=aa[2],n=int(aa[3]),
                                     first_input=0,neon=aa[4],rvv=bb[4])
            counts['vlen']=v
            counts['first_outside_c007_witness']=witness
            assert counts['valid_non_nan_mismatches']==0
            assert counts['outside_c007_mismatches']>0
            status['comparisons'].append(counts)
        status['differential_completed']=True
        status['rvv_original_vs_lowered_bits_equal']=True
    finally:
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    return 3

if __name__=='__main__':
    raise SystemExit(main())
