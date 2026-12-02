#!/usr/bin/env python3
"""Build and run difftest/rvv_mem.c at VLEN 128/256/512 on qemu-riscv64 7.2 and 11.1.3.
usage: rvv_mem_run.py OUTDIR  -> OUTDIR/rvv_mem<V>.out (7.2), rvv_mem<V>q11.out (11.1.3); exit 1 if any run differs from the first.
qemu 7.2 occasionally dies with a spurious SIGSEGV; such a run is retried (retries printed)."""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'
ZIG = T + '/ziglang/zig'
Q72, Q11 = T + '/qemu-riscv64-static', T + '/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'

out = os.path.abspath(sys.argv[1])
os.makedirs(out, exist_ok=True)
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=out + '/zc', ZIG_LOCAL_CACHE_DIR=out + '/zc')
r = subprocess.run([ZIG, 'cc', '-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v', '-O2', '-ffp-contract=off', '-static',
                    os.path.join(HERE, 'rvv_mem.c'), '-o', out + '/rvv_mem'], capture_output=True, text=True, env=env)
if r.returncode:
    print(r.stderr)
    sys.exit(1)
res, retries = {}, []
for v in (128, 256, 512):
    for tag, q in (('', Q72), ('q11', Q11)):
        cmd = [q, '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v, out + '/rvv_mem']
        for k in range(12):
            p = subprocess.run(cmd, capture_output=True)
            if p.returncode == 0:
                if k:
                    retries.append((q.split('/')[-1], v, k))
                res['rvv_mem%d%s.out' % (v, tag)] = p.stdout
                break
        else:
            print('qemu failed 12 times', cmd)
            sys.exit(1)
for k, b in res.items():
    open(os.path.join(out, k), 'wb').write(b)
print({k: b.count(b'\n') for k, b in res.items()}, 'retries:', retries)
# the three VLENs differ (N differs); the two qemu versions must agree per VLEN
ok = all(res['rvv_mem%d.out' % v] == res['rvv_mem%dq11.out' % v] for v in (128, 256, 512))
print('qemu 7.2 == 11.1.3 for every VLEN:', ok)
os.remove(out + '/rvv_mem')
sys.exit(0 if ok else 1)
