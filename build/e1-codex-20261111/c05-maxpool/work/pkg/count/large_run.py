#!/usr/bin/env python3
"""Finite-budget attempt of the large-K ORIGINAL kernel witness.
Completed partial evidence -> rc=3, timeout/allocation/execution failure -> rc=1.
Separate from count/run.py so memory-heavy evidence is explicitly scheduled.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(WORK / 'cex'))
from run import TOOLS, PINS, sha

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--jobs', type=int, default=32)
p.add_argument('--run-dir', type=Path, required=True)
p.add_argument('--timeout', type=int, default=120)
a = p.parse_args()
r = a.run_dir.resolve()
assert a.jobs == 32 and WORK in r.parents and 1 <= a.timeout <= 7200
assert not r.exists() or not any(r.iterdir())
r.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(r / 'zig-global'), ZIG_LOCAL_CACHE_DIR=str(r / 'zig-local'))
s = dict(scope='large_K_original_kernel_execution', partial=True, passed=False,
         whole_kernel_verified=False, execution_gate_passed=False, commands=[],
         jobs=a.jobs, entrypoint_argv=[sys.executable, *sys.argv],
         started_utc=datetime.now(timezone.utc).isoformat(),
         source_sha256=PINS, harness_sha256=sha(WORK / 'count/large_harness.c'))
s['runner_sha256'] = sha(__file__)
s['compile_flags_note'] = 'Disable compiler auto-vectorization of harness table fill; explicit kernel intrinsics remain present.'

def execute(label, cmd, timeout):
    t = time.monotonic()
    # Direct log files preserve progress and survive timeout.
    with (r / (label + '.stdout')).open('wb') as out, (r / (label + '.stderr')).open('wb') as err:
        try:
            x = subprocess.run(list(map(str, cmd)), cwd=WORK, env=env,
                               stdout=out, stderr=err, timeout=timeout)
            code = x.returncode
        except subprocess.TimeoutExpired:
            code = 124
    s['commands'].append(dict(label=label, argv=list(map(str, cmd)), cwd=str(WORK),
                              timeout_seconds=timeout, returncode=code, seconds=time.monotonic() - t))
    return code

try:
    tools = dict(zig=TOOLS / 'ziglang/zig', A=TOOLS / 'qemu-aarch64-static', B=TOOLS / 'qemu-riscv64-static')
    lock = json.loads((WORK / 'cex/tools.json').read_text())['sha256']
    assert sha(tools['zig']) == lock['zig'] and sha(tools['A']) == lock['a7'] and sha(tools['B']) == lock['r7']
    s['tools'] = {k: dict(path=str(v), sha256=sha(v)) for k, v in tools.items()}
    for n, h in PINS.items(): assert sha(WORK / n) == h
    for side, target in [('A', 'aarch64-linux-musl'), ('B', 'riscv64-linux-musl')]:
        cmd = [tools['zig'], 'cc', '-target', target, '-std=c11', '-O2', '-static',
               '-fno-fast-math', '-ffp-contract=off', '-fno-vectorize', '-fno-slp-vectorize',
               '-DTEST_NEON' if side == 'A' else '-DTEST_RVV']
        if side == 'B': cmd += ['-mcpu=baseline_rv64+v']
        cmd += [WORK / 'count/large_harness.c', '-o', r / (side + '.elf')]
        assert execute('compile-' + side, cmd, 120) == 0, 'compile-' + side
    # Four independent QEMUs, at most 4*17.18 GB of pointer tables. The caller
    # must coordinate that aggregate memory before this full witness run.
    configs = [('A', [tools['A'], r / 'A.elf'], '3f800000')]
    configs += [('B-v%d' % v, [tools['B'], '-cpu', 'rv64,v=true,vlen=%d,elen=64,vext_spec=v1.0' % v,
                             r / 'B.elf'], '42c80000') for v in (128, 256, 512)]
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        pending = [(name, expect, pool.submit(execute, name, cmd, a.timeout)) for name, cmd, expect in configs]
        failures = []
        for name, expect, future in pending:
            code = future.result()
            if code != 0:
                failures.append(dict(configuration=name, returncode=code))
                continue
            result = json.loads((r / (name + '.stdout')).read_text())
            assert result == dict(K=2147549184, table_bytes=17180393472, bits=expect, guard_ok=True), result
        if failures:
            s['failures'] = failures
            raise RuntimeError('QEMU failures/timeouts (not counterexample results): ' + str(failures))
    s.update(execution_gate_passed=True, configurations=4)
except Exception as e:
    s['error'] = repr(e)
finally:
    s['finished_utc'] = datetime.now(timezone.utc).isoformat()
    s['standalone_exit_code'] = 3 if s['execution_gate_passed'] else 1
    (r / 'status.json').write_text(json.dumps(s, indent=2) + '\n')
print('Large count gate passed.' if s['execution_gate_passed'] else 'Large count attempt incomplete: ' + s.get('error', 'unknown'))
raise SystemExit(s['standalone_exit_code'])
