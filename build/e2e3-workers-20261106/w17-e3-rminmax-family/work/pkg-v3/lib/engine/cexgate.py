"""Gate `original_counterexample`: the original NEON kernel A and the original RVV kernel B (impl/, byte-identical to XNNPACK) are
compared on QEMU with a fixed set of inputs (lib/cex/harness.c).  Required outcome per VLEN in (128, 256, 512):
  original B, rvv_ta_all_1s=true   : A != B on at least one input        (the non-equivalence; needs batch = k*VLMAX + r, r > 0)
  original B, rvv_ta_all_1s=false  : A == B on every input               (the divergence needs a tail-agnostic implementation that writes ones)
  variant  B_fixed (tail-undisturbed), both settings : A == B on every input
  NEON A against the scalar reference in the harness: 0 mismatches.
The emulated RVV 1.0 core is QEMU's `rvv_ta_all_1s` setting, which is one of the behaviours the architecture allows for tail-agnostic lanes."""
from pathlib import Path
import os
import subprocess

OPS = {'rmin': 0, 'rmax': 1, 'rminmax': 2}


def run(k, pkg, run_dir, work, tools_dir, vlens, execute):
    root = tools_dir.parents[2]
    zig = tools_dir / 'ziglang/zig'
    xnn = root / 'benchmark/XNNPACK'
    cex = work / 'lib/cex'
    out = run_dir / 'cex'
    out.mkdir(parents=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / 'zig-global'), ZIG_LOCAL_CACHE_DIR=str(out / 'zig-local'))
    signed = 1 if k.t == 's8' else 0
    defs = lambda fn: ['-DKERNEL=' + fn, '-DTYPE=' + ('int8_t' if signed else 'uint8_t'), '-DOP=%d' % OPS[k.op], '-DSIGNED=%d' % signed]
    rv = ['-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v']
    builds = {'neon': (pkg / k.neon_src, ['-target', 'aarch64-linux-musl'], k.neon_fn),
              'orig': (pkg / k.rvv_src, rv, k.rvv_fn), 'tu': (pkg / k.tu_src, rv, k.rvv_fn)}
    binaries = {}
    for name, (src, target, fn) in builds.items():
        binaries[name] = out / name
        cmd = [zig, 'cc', *target, '-O2', '-static', *defs(fn), '-I', xnn, '-I', xnn / 'include', '-I', cex / 'stub-include',
               src, cex / 'harness.c', '-o', binaries[name]]
        r = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, env=env, timeout=600)
        assert r.returncode == 0, 'cex build failed: ' + name + '\n' + r.stderr[-2000:]
    retries = []

    def emulate(cmd):
        for attempt in range(4):
            r = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=600)
            if r.returncode == 0:
                return r.stdout.splitlines(), r.stderr.strip().splitlines()[-1]
            retries.append('rc=%d attempt %d: %s' % (r.returncode, attempt + 1, r.stderr.strip()[-200:]))
        raise AssertionError('QEMU failed 4 times: ' + ' '.join(map(str, cmd[-3:])))

    lines_a, stats_a = emulate([tools_dir / 'qemu-aarch64-static', binaries['neon']])
    assert stats_a.endswith('mismatches_vs_reference=0'), 'NEON kernel disagrees with the reference: ' + stats_a
    result = {'neon_vs_reference': stats_a, 'cases': len(lines_a), 'per_vlen': {}}
    for vlen in vlens:
        entry = {}
        for ta1 in ('true', 'false'):
            cpu = 'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=%s,rvv_ma_all_1s=%s' % (vlen, ta1, ta1)
            for name in ('orig', 'tu'):
                lines_b, stats_b = emulate([tools_dir / 'qemu-riscv64-static', '-cpu', cpu, binaries[name]])
                assert len(lines_a) == len(lines_b)
                diff = [(a, b) for a, b in zip(lines_a, lines_b) if a != b]
                entry['%s ta_all_1s=%s' % (name, ta1)] = {'A_vs_B_differences': len(diff), 'B_vs_reference': stats_b,
                                                         'first_difference': ({'A': diff[0][0], 'B': diff[0][1]} if diff else None)}
        o1, o0 = entry['orig ta_all_1s=true'], entry['orig ta_all_1s=false']
        assert o1['A_vs_B_differences'] > 0, 'no counterexample found for the original B at VLEN %d' % vlen
        assert o0['A_vs_B_differences'] == 0, 'original B differs from A even with tail-agnostic = old values at VLEN %d' % vlen
        for ta1 in ('true', 'false'):
            assert entry['tu ta_all_1s=' + ta1]['A_vs_B_differences'] == 0, 'B_fixed differs from A at VLEN %d' % vlen
        result['per_vlen'][vlen] = entry
    result['qemu_retries'] = retries
    return result
