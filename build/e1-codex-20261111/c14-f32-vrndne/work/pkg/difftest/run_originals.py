#!/usr/bin/env python3
"""Finite, original-body A/Bopt differential regression, not a kernel proof."""
import concurrent.futures
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
PKG = HERE.parent
ROOT = Path('/srv/home/yuechunsun/tools/lean')
TOOLS = ROOT / 'research/sol-pipeline-comparison-20261030/tools'
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=False)
START = time.time()
COMMANDS = []
ENV = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(OUT/'zig-cache'),
           ZIG_LOCAL_CACHE_DIR=str(OUT/'zig-local'))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(label, argv, timeout=300):
    command = ['prlimit', '--as=34359738368', '--', *map(str, argv)]
    completed = subprocess.run(command, env=ENV, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=timeout)
    (OUT/(label+'.out')).write_bytes(completed.stdout)
    (OUT/(label+'.err')).write_bytes(completed.stderr)
    COMMANDS.append({'label': label, 'argv': command, 'rc': completed.returncode,
                     'timeout': timeout})
    if completed.returncode:
        raise RuntimeError(f'{label}: rc={completed.returncode}; see {OUT/(label+".err")}')
    return OUT/(label+'.out')


def nan(u):
    return u & 0x7fffffff > 0x7f800000


def observe(a, b):
    return a == b or (nan(a) and nan(b)) or ((a & 0x7fffffff) == (b & 0x7fffffff) == 0)


def oracle(u):
    if (u & 0x7fffffff) >= 0x4b000000:
        return u
    x = struct.unpack('<f', struct.pack('<I', u))[0]
    z = float(round(x))
    z = math.copysign(z, x)
    return struct.unpack('<I', struct.pack('<f', z))[0]


status = {'argv': [sys.executable, *sys.argv], 'jobs': 32,
          'partial': True, 'whole_kernel_verified': False, 'commands': COMMANDS}
try:
    zig = TOOLS/'ziglang/zig'
    # Verify package-local frozen sources without consulting a sibling work/impl.
    ledger = json.loads((PKG/'ledger.json').read_text())
    for name in ['f32-vrndne.A-neon.c', 'f32-vrndne.Bopt-rvv.c']:
        relative = 'impl/'+name
        assert digest(PKG/relative) == ledger['frozen_sources_sha256'][relative], relative
    for target, extra, name in [('aarch64-linux-musl', [], 'neon'),
                              ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v'], 'rvv')]:
        run('build-'+name, [zig, 'cc', '-target', target, *extra, '-O2',
                           '-ffp-contract=off', '-fno-fast-math', '-static',
                           HERE/'originals.c', '-o', OUT/name], timeout=300)
    lowered = len(sys.argv) == 4
    if lowered:
        nd, rd = map(lambda p: Path(p).resolve(), sys.argv[2:])
        nc = nd/'unit.normalized.c'
        text = nc.read_text()
        # Replace only the parser declaration prelude with real platform types.
        # The generated kernel signature and body remain an exact substring.
        body = text[text.index('void test_neon('):]
        (OUT/'neon-body.c').write_text(body)
        assert (OUT/'neon-body.c').read_text() == body
        assert '#define qcp_copy_' not in (HERE/'originals.c').read_text()
        for name, target, extra in [
            ('neon', 'aarch64-linux-musl', ['-DQCP_XC_ALIASCHECK',
             '-DLOWERED_NEON_BODY="'+str(OUT/'neon-body.c')+'"',
             '-DLOWERED_NEON_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"']),
            ('rvv', 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v', '-I'+str(rd),
             '-DLOWERED_RVV_BODY="'+str(rd/'f32-vrndne.Bopt-rvv.lowered.c')+'"'])]:
            run('build-lowered-'+name, [zig, 'cc', '-target', target, *extra,
                '-O2', '-ffp-contract=off', '-fno-fast-math', '-static',
                HERE/'originals.c', '-o', OUT/('lowered-'+name)], timeout=300)
        status['lowering_sha256'] = {str(p):digest(p) for p in [
            nc, nd/'qcp_neon_ptr_ops.h', rd/'f32-vrndne.Bopt-rvv.lowered.c',
            rd/'qcp_rvv_ptr_ops.h']}
        status['copy_body_validation'] = 'Generated NEON header included, original copy macros executed; no harness redefinition.'
    scenarios = []
    for version, qa, qr in [
        ('72', TOOLS/'qemu-aarch64-static', TOOLS/'qemu-riscv64-static'),
        ('11', TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
         TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
        scenarios.append(('neon'+version, [qa, OUT/'neon']))
        for v in [128, 256, 512]:
            cpu = f'rv64,v=true,vlen={v},vext_spec=v1.0'
            scenarios.append((f'rvv{v}-{version}', [qr, '-cpu', cpu, OUT/'rvv']))
            if version == '72':
                scenarios.append((f'rvv{v}-{version}-tail1',
                                  [qr, '-cpu', cpu+',rvv_ta_all_1s=true', OUT/'rvv']))
    if lowered:
        scenarios += [(label+'-lowered', [*argv[:-1],
            OUT/('lowered-'+Path(argv[-1]).name)]) for label, argv in scenarios.copy()]
    with concurrent.futures.ThreadPoolExecutor(max_workers=32) as pool:
        paths = list(pool.map(lambda item: run(*item), scenarios))
    reference = paths[0].read_text().splitlines()
    count = len(reference)
    bit_differences = {}
    for path in paths:
        lines = path.read_text().splitlines()
        assert len(lines) == count
        assert lines[0] == "0 1 0 00000000 00000000", (path.name,"spec witness")
        differences = 0
        for expected, actual in zip(reference, lines):
            e, a = expected.split(), actual.split()
            assert e[:4] == a[:4]
            x, y, z = int(a[3],16), int(a[4],16), int(e[4],16)
            assert observe(y, z), (path.name, actual, expected)
            assert observe(y, oracle(x)), (path.name, actual, 'oracle')
            differences += y != z
        bit_differences[path.name] = differences
    binaries = [zig, *{Path(str(s[1][0])) for s in scenarios}]
    assert '#include "../spec/compare.c"' in (HERE/'originals.c').read_text()
    status.update(rc=0, regression_passed=True, comparator_original_body_executed=True, spec_witness_passed=True, lanes_per_scenario=count,
                  scenarios=len(paths), bit_differences_vs_neon=bit_differences,
                  tool_sha256={str(p): digest(p) for p in binaries},
                  source_sha256={str(p): digest(p) for p in [HERE/'originals.c',
                      *sorted((HERE.parent/'impl').glob('*.c'))]})
except Exception as error:
    status.update(rc=1, regression_passed=False, error=str(error))
finally:
    status['seconds'] = time.time()-START
    (OUT/'status.json').write_text(json.dumps(status, indent=2)+'\n')
print(json.dumps({k:v for k,v in status.items() if k in
                 ['rc','regression_passed','lanes_per_scenario','scenarios','seconds','error']}))
sys.exit(status['rc'])
