#!/usr/bin/env python3
"""Original-body QEMU differential evidence; this is not a proof gate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

PKG = Path(__file__).resolve().parents[1]

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--repo', type=Path, required=True)
    ap.add_argument('--lowered-neon', type=Path)
    ap.add_argument('--lowered-rvv', type=Path)
    args = ap.parse_args()
    run = args.run_dir.resolve()
    run.mkdir(parents=True, exist_ok=True)
    if any(run.iterdir()):
        raise RuntimeError('Run directory must be empty')
    repo = args.repo.resolve()
    tool = repo/'research/sol-pipeline-comparison-20261030/tools'
    zig = tool/'ziglang/zig'
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(run/'zig-global'),
               ZIG_LOCAL_CACHE_DIR=str(run/'zig-local'))
    records = []
    status = {'kind':'original_body_differential_only', 'passed':False,
              'proof_complete':False, 'command_line':__import__('sys').argv,
              'records':records, 'sources':{str(p.relative_to(PKG)):sha(p)
              for p in (PKG/'impl').glob('*.c')}, 'tools':{}}
    for p in (zig,tool/'qemu-aarch64-static',tool/'qemu-riscv64-static'):
        status['tools'][str(p.relative_to(repo))]=sha(p)
    ledger=json.loads((PKG/'ledger.json').read_text())
    if status['tools'] != ledger['external_tool_sha256']:
        raise RuntimeError('External tool identity changed')
    for name,digest in ledger['package_sha256'].items():
        if sha(PKG/name)!=digest:
            raise RuntimeError('Package identity changed: '+name)
    def command(cmd,out):
        t=time.monotonic()
        with (run/out).open('wb') as f:
            proc=subprocess.run([str(x) for x in cmd],stdout=f,stderr=subprocess.STDOUT,
                                env=env,timeout=240)
        records.append({'argv':[str(x) for x in cmd], 'rc':proc.returncode,
                        'wall_seconds':time.monotonic()-t, 'output':out,
                        'children_maxrss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss})
        if proc.returncode:
            raise RuntimeError('Command failed: '+out)
    try:
        for side,target,flags in [('A','aarch64-linux-musl',['-DSIDE_NEON']),
                                  ('B','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
            command([zig,'cc','-target',target,'-O2','-static','-ffp-contract=off',*flags,
                     PKG/'difftest/original.c','-o',run/side],side+'-build.log')
        command([tool/'qemu-aarch64-static',run/'A'],'A.out')
        base=(run/'A.out').read_text().splitlines()
        status['profiles']={}
        for vlen in (128,256,512):
            command([tool/'qemu-riscv64-static','-cpu',
                     f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',run/'B'],f'B-{vlen}.out')
            other=(run/f'B-{vlen}.out').read_text().splitlines()
            if len(base)!=len(other):
                raise RuntimeError('Output cardinality mismatch')
            count={'calls':len(base),'conditional_calls':0,'conditional_mismatches':0,
                   'unconditional_mismatches':0,'first_counterexample':None}
            for a,b in zip(base,other):
                ka,oa=a.rsplit(' ',1); kb,ob=b.rsplit(' ',1)
                if ka!=kb: raise RuntimeError('Case identity mismatch')
                n,lo,hi,pattern=map(int,ka.split())
                if lo<=hi:
                    count['conditional_calls']+=1
                    count['conditional_mismatches']+=int(oa!=ob)
                if oa!=ob:
                    count['unconditional_mismatches']+=1
                    if count['first_counterexample'] is None:
                        count['first_counterexample']={'n':n,'lo':lo,'hi':hi,
                          'pattern':pattern,'A_hex':oa,'Bopt_hex':ob}
            assert count['conditional_calls']>0
            assert count['conditional_mismatches']==0
            assert count['unconditional_mismatches']>0
            assert count['first_counterexample']=={
                'n':1,'lo':1,'hi':0,'pattern':0,'A_hex':'01','Bopt_hex':'00'}
            status['profiles'][str(vlen)]=count
        if args.lowered_neon or args.lowered_rvv:
            assert args.lowered_neon and args.lowered_rvv
            neon=args.lowered_neon.resolve();rvv=args.lowered_rvv.resolve()
            text=neon.read_text();text=text[text.index('void test_neon('):]
            native_neon=run/'lowered-neon.c'
            native_neon.write_text('#include "qcp_neon_ptr_ops.h"\n'+text)
            for side,target,flags,source,header in [
                ('A-lower','aarch64-linux-musl',['-DSIDE_NEON'],native_neon,neon.parent),
                ('B-lower','riscv64-linux-musl',['-mcpu=baseline_rv64+v'],rvv,rvv.parent)]:
                command([zig,'cc','-target',target,'-O2','-static','-ffp-contract=off',*flags,
                    '-DLOWERED_NATIVE="'+str(source)+'"','-I'+str(header),PKG/'difftest/original.c',
                    '-o',run/side],side+'-build.log')
            command([tool/'qemu-aarch64-static',run/'A-lower'],'A-lower.out')
            assert (run/'A-lower.out').read_bytes()==(run/'A.out').read_bytes()
            for vlen in (128,256,512):
                command([tool/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={vlen},elen=64,vext_spec=v1.0',
                    run/'B-lower'],f'B-lower-{vlen}.out')
                assert (run/f'B-lower-{vlen}.out').read_bytes()==(run/f'B-{vlen}.out').read_bytes()
            status['lowered_bodies_match_originals']=True
            status['copy_headers_sha256']={f:sha(p) for f,p in [
              ('neon',neon.parent/'qcp_neon_ptr_ops.h'),('rvv',rvv.parent/'qcp_rvv_ptr_ops.h')]}
        status['comparison_body_checked']=True
        status['passed']=True
    finally:
        (run/'difftest-status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps(status['profiles'],indent=2))

if __name__=='__main__':
    main()
