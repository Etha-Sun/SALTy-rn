#!/usr/bin/env python3
"""Build and run difftest/neon_lists.c (real AArch64 NEON intrinsics) on qemu-aarch64 7.2 and 11.1.3.
usage: neon_lists_run.py OUTDIR -> OUTDIR/neon_lists.out (7.2), neon_lists_q11.out (11.1.3); exit 1 if they differ."""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'
ZIG = T + '/ziglang/zig'
Q72, Q11 = T + '/qemu-aarch64-static', T + '/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'

out = os.path.abspath(sys.argv[1])
os.makedirs(out, exist_ok=True)
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=out + '/zc', ZIG_LOCAL_CACHE_DIR=out + '/zc')
r = subprocess.run([ZIG, 'cc', '-target', 'aarch64-linux-musl', '-O2', '-ffp-contract=off', '-static',
                    os.path.join(HERE, 'neon_lists.c'), '-o', out + '/neon_lists'], capture_output=True, text=True, env=env)
if r.returncode:
    print(r.stderr)
    sys.exit(1)
res = {}
for tag, q in (('', Q72), ('_q11', Q11)):
    p = subprocess.run([q, out + '/neon_lists'], capture_output=True)
    if p.returncode:
        print('qemu failed', q, p.returncode, p.stderr[:300])
        sys.exit(1)
    res['neon_lists%s.out' % tag] = p.stdout
for k, b in res.items():
    open(os.path.join(out, k), 'wb').write(b)
print({k: b.count(b'\n') for k, b in res.items()})
ok = res['neon_lists.out'] == res['neon_lists_q11.out']
print('qemu 7.2 == 11.1.3:', ok)
os.remove(out + '/neon_lists')
sys.exit(0 if ok else 1)
