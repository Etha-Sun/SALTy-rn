#!/usr/bin/env python3
"""Replay finite order mismatch on unchanged A/Bopt under QEMU."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

WORK = Path(__file__).resolve().parents[1]
ROOT = next(p for p in WORK.parents if (p/'.local/qcp/env-exec.sh').is_file())
SOL = ROOT / 'research/sol-pipeline-comparison-20261030/tools'
RD = Path(sys.argv[1]).resolve()
RD.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(WORK/'cache/zig-global'), ZIG_LOCAL_CACHE_DIR=str(RD/'zig-local'))
records = []

def run(argv, name):
    p = subprocess.run([str(a) for a in argv], env=env, text=True, capture_output=True, timeout=180)
    (RD / (name+'.stdout')).write_text(p.stdout)
    (RD / (name+'.stderr')).write_text(p.stderr)
    records.append({'argv': [str(a) for a in argv], 'rc': p.returncode,
                    'stdout': p.stdout, 'stderr_file': name+'.stderr'})
    if p.returncode:
        raise RuntimeError(f'{name}: rc {p.returncode}: {p.stderr[-2000:]}')
    return p.stdout

try:
    outputs = {}
    lowered = WORK/'proof/lowered/rvv/f32-dwconv2d-chw.Bopt-rvv.lowered.c'
    implementations = ['neon', 'rvv'] + (['rvv-lowered'] if lowered.is_file() else [])
    for implementation in implementations:
        isa = 'neon' if implementation == 'neon' else 'rvv'
        binary = RD/(implementation+'.elf')
        flags = ['-target', 'aarch64-linux-musl', '-DNEON'] if isa == 'neon' else ['-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v+zvfh']
        if implementation == 'rvv-lowered':
            flags += ['-DLOWERED_RVV_SOURCE="'+str(lowered)+'"']
        run([SOL/'ziglang/zig', 'cc', *flags, '-O2', '-static', '-ffp-contract=off',
             '-I'+str(ROOT/'benchmark/XNNPACK'), '-I'+str(ROOT/'tools/rvv_ptr_lower/stub-include'),
             WORK/'cex/original.c', '-lm', '-o', binary], implementation+'-compile')
        for vl in ([None] if isa == 'neon' else [128,256,512]):
            for tail in ([False] if isa=='neon' else [False,True]):
                tag = f'{implementation}-{vl}-{tail}'
                cpu = ['-cpu',f'rv64,v=true,vlen={vl},elen=64,vext_spec=v1.0'+(',rvv_ta_all_1s=true' if tail else '')] if isa=='rvv' else []
                outputs[tag] = run([SOL/f'qemu-{"aarch64" if isa=="neon" else "riscv64"}-static',*cpu,binary],tag).strip()
    assert outputs['neon-None-False'].splitlines()[0].split()[2] == '3f800000', outputs
    assert all(line.splitlines()[0].split()[2] == '00000000' for tag,line in outputs.items() if tag.startswith('rvv')), outputs
    assert all(line.splitlines()[1] == 'zero-witness 00000000' for line in outputs.values()), outputs
    nan_a = int(outputs['neon-None-False'].splitlines()[2].split()[1],16)
    assert nan_a & 0x7f800000 == 0x7f800000 and nan_a & 0x007fffff, outputs
    assert all(line.splitlines()[2] == 'nan-clamp ce800000' for tag,line in outputs.items() if tag.startswith('rvv')), outputs
    for tag,line in outputs.items():
        if tag.startswith('rvv-lowered-'):
            assert line == outputs[tag.replace('rvv-lowered-', 'rvv-')], outputs
    status = {'command': [sys.executable,*sys.argv], 'partial':True, 'passed':False,
              'counterexample_reproduced':True, 'lowered_rvv_checked':lowered.is_file(),
              'outputs':outputs, 'commands':records,
              'source_sha256': {str(p.relative_to(WORK)):hashlib.sha256(p.read_bytes()).hexdigest()
                for p in [WORK/'impl/f32-dwconv2d-chw.A-neon.c',WORK/'impl/f32-dwconv2d-chw.Bopt-rvv.c',WORK/'cex/original.c']}, 'rc':3}
    (RD/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps(outputs,indent=2))
    print('Original counterexample reproduced; whole package remains PARTIAL (rc=3).')
    sys.exit(3)
except Exception as error:
    (RD/'status.json').write_text(json.dumps({'command':[sys.executable,*sys.argv], 'partial':True,
        'passed':False, 'counterexample_reproduced':False, 'commands':records, 'error':str(error),'rc':1},indent=2)+'\n')
    raise
