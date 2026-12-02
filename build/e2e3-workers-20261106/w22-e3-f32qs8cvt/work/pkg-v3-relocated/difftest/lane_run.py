#!/usr/bin/env python3
"""Build and run difftest/lane_ops.c: NEON (qemu-aarch64 7.2 and 11.1.3) and RVV (qemu-riscv64 7.2 / 11.1.3, VLEN 128/256/512).
usage: lane_run.py OUTDIR   -> OUTDIR/{neon.out, rvv128.out, rvv256.out, rvv512.out, *q11.out}; exit 1 if any two RVV runs differ
or the two qemu versions disagree.  qemu 7.2 occasionally dies with a spurious SIGSEGV; such a run is retried (retries logged)."""
import hashlib, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/srv/home/yuechunsun/tools/lean'
T = ROOT + '/research/sol-pipeline-comparison-20261030/tools'
ZIG = T + '/ziglang/zig'
Q = {'a72': T + '/qemu-aarch64-static', 'r72': T + '/qemu-riscv64-static',
     'a11': T + '/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64', 'r11': T + '/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'}


def build(out):
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=out + '/zc', ZIG_LOCAL_CACHE_DIR=out + '/zc')
    src = os.path.join(HERE, 'lane_ops.c')
    for tgt, extra, name in (('aarch64-linux-musl', [], 'neon'), ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v'], 'rvv')):
        r = subprocess.run([ZIG, 'cc', '-target', tgt] + extra + ['-O2', '-ffp-contract=off', '-static', src, '-o', out + '/lane_' + name],
                           capture_output=True, text=True, env=env)
        if r.returncode:
            print(r.stderr)
            sys.exit(1)


def run(cmd, retries):
    for k in range(12):
        r = subprocess.run(cmd, capture_output=True)
        if r.returncode == 0:
            if k:
                retries.append((cmd[0].split('/')[-1], k))
            return r.stdout
    raise RuntimeError(('qemu failed 12 times', cmd))


def main():
    out = os.path.abspath(sys.argv[1])
    os.makedirs(out, exist_ok=True)
    build(out)
    res, retries = {}, []
    res['neon.out'] = run([Q['a72'], out + '/lane_neon'], retries)
    res['neonq11.out'] = run([Q['a11'], out + '/lane_neon'], retries)
    for v in (128, 256, 512):
        cpu = 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v
        res['rvv%d.out' % v] = run([Q['r72'], '-cpu', cpu, out + '/lane_rvv'], retries)
        res['rvv%dq11.out' % v] = run([Q['r11'], '-cpu', cpu, out + '/lane_rvv'], retries)
    for k, v in res.items():
        open(os.path.join(out, k), 'wb').write(v)
    rv = [v for k, v in res.items() if k.startswith('rvv')]
    ok = all(x == rv[0] for x in rv) and res['neon.out'] == res['neonq11.out']
    summ = {'sha256': {k: hashlib.sha256(v).hexdigest() for k, v in sorted(res.items())}, 'lines': {k: v.count(b'\n') for k, v in sorted(res.items())},
            'rvv_runs_identical': all(x == rv[0] for x in rv), 'neon_qemu_versions_identical': res['neon.out'] == res['neonq11.out']}
    json.dump(summ, open(os.path.join(out, 'lane_run.summary.json'), 'w'), indent=1)
    print(json.dumps(summ, indent=1), 'retries:', retries)
    sys.exit(0 if ok else 1)


main()
