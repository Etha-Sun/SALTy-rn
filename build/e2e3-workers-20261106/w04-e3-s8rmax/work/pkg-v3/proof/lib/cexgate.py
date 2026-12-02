"""Gate `original_counterexample`: the ORIGINAL NEON kernel A and the ORIGINAL RVV kernel B (impl/, byte-identical to XNNPACK 867d5a34)
are built for their real targets and run on QEMU on the same inputs (proof/cex/harness.c).  The outputs of A and B are compared with
each other, line by line; the scalar reference is only a sanity check.  Required outcome, per VLEN in (128, 256, 512):
  original B, rvv_ta_all_1s=true   : A != B on at least one input, and in particular on batch = VLEN+1, all inputs -128, init -128
                                     (A = -128, B = -1)                      [XN-003: the non-equivalence]
  original B, rvv_ta_all_1s=false  : A == B on every input                  [the divergence needs a tail-agnostic core that writes ones]
  variant B_fixed (V-006, tail-undisturbed), both settings: A == B on every input
  original A against the scalar reference: 0 mismatches.
`rvv_ta_all_1s` is QEMU's tail-agnostic = all-ones behaviour, one of the behaviours RVV 1.0 allows for tail-agnostic lanes."""
from pathlib import Path
import filecmp
import os
import subprocess


def run(pkg, run_dir, tools_dir, vlens):
    root = Path(tools_dir).parents[2]
    zig = Path(tools_dir) / 'ziglang/zig'
    xnn = root / 'benchmark/XNNPACK'
    out = run_dir / 'cex'
    out.mkdir(parents=True)
    # impl/ is the original: byte-identical to the pinned XNNPACK files
    for mine, theirs in [('impl/s8-rmax-neon-u32-acc2.c', 'src/s8-rminmax/gen/s8-rmax-neon-u32-acc2.c'),
                         ('impl/s8-rmax-rvv-u8v.c', 'src/s8-rminmax/gen/s8-rmax-rvv-u8v.c'),
                         ('impl/s8-neon.h', 'src/xnnpack/simd/s8-neon.h')]:
        assert filecmp.cmp(pkg / mine, xnn / theirs, shallow=False), mine + ' differs from XNNPACK ' + theirs
    # the build uses the package's own copy of the NEON SIMD header (it is the XNNPACK one, checked above)
    inc = out / 'inc/src/xnnpack/simd'
    inc.mkdir(parents=True)
    (inc / 's8-neon.h').write_bytes((pkg / 'impl/s8-neon.h').read_bytes())
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / 'zig-global'), ZIG_LOCAL_CACHE_DIR=str(out / 'zig-local'))
    rv = ['-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v']
    builds = {'neon': (pkg / 'impl/s8-rmax-neon-u32-acc2.c', ['-target', 'aarch64-linux-musl'], 'xnn_s8_rmax_ukernel__neon_u32_acc2'),
              'orig': (pkg / 'impl/s8-rmax-rvv-u8v.c', rv, 'xnn_s8_rmax_ukernel__rvv_u8v'),
              'tu': (pkg / 'variants/s8-rmax-rvv-u8v.fixed.c', rv, 'xnn_s8_rmax_ukernel__rvv_u8v')}
    binaries = {}
    for name, (src, target, fn) in builds.items():
        binaries[name] = out / name
        cmd = [zig, 'cc', *target, '-O2', '-static', '-DKERNEL=' + fn, '-I', out / 'inc', '-I', xnn, '-I', xnn / 'include',
               '-I', pkg / 'tools-cfg/stub-include', src, pkg / 'proof/cex/harness.c', '-o', binaries[name]]
        r = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, env=env, timeout=600)
        assert r.returncode == 0, 'cex build failed: ' + name + '\n' + r.stderr[-2000:]
    retries = []

    def emulate(cmd):
        for attempt in range(4):   # QEMU 7.2 user mode has an occasional transient segfault; retries are reported
            r = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=900)
            if r.returncode == 0:
                return r.stdout.splitlines(), r.stderr.strip().splitlines()[-1]
            retries.append('rc=%d attempt %d: %s' % (r.returncode, attempt + 1, r.stderr.strip()[-200:]))
        raise AssertionError('QEMU failed 4 times: ' + ' '.join(map(str, cmd[-3:])))

    lines_a, stats_a = emulate([Path(tools_dir) / 'qemu-aarch64-static', binaries['neon']])
    assert stats_a.endswith('mismatches_vs_reference=0'), 'original NEON kernel disagrees with the reference: ' + stats_a
    (out / 'neon.out').write_text('\n'.join(lines_a) + '\n')
    result = {'neon_original_vs_reference': stats_a, 'cases': len(lines_a), 'per_vlen': {}}
    for vlen in vlens:
        entry = {}
        for ta1 in ('true', 'false'):
            cpu = 'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=%s,rvv_ma_all_1s=%s' % (vlen, ta1, ta1)
            for name in ('orig', 'tu'):
                lines_b, stats_b = emulate([Path(tools_dir) / 'qemu-riscv64-static', '-cpu', cpu, binaries[name]])
                assert len(lines_a) == len(lines_b)
                (out / ('%s-vlen%d-ta1s-%s.out' % (name, vlen, ta1))).write_text('\n'.join(lines_b) + '\n')
                # the harness prints "n pat a b init | out"; compare the whole line (inputs identical, outputs from A and from B)
                diff = [(a, b) for a, b in zip(lines_a, lines_b) if a != b]
                entry['%s ta_all_1s=%s' % (name, ta1)] = {
                    'A_vs_B_differences': len(diff), 'B_vs_reference': stats_b,
                    'first_difference': ({'A': diff[0][0], 'B': diff[0][1]} if diff else None)}
                if name == 'orig' and ta1 == 'true':
                    named = '%d 0 -128 -128 -128 | ' % (vlen + 1)    # batch = VLEN+1, all -128, init -128
                    pairs = [(a, b) for a, b in zip(lines_a, lines_b) if a.startswith(named)]
                    assert len(pairs) == 1, 'named counterexample case missing in the harness output'
                    assert pairs[0][0].endswith('| -128') and pairs[0][1].endswith('| -1'), \
                        'named counterexample not reproduced at VLEN %d: %s' % (vlen, pairs)
                    entry['named_counterexample'] = {'batch': vlen + 1, 'input': 'all -128', 'init': -128, 'A': -128, 'B_original': -1}
        o1, o0 = entry['orig ta_all_1s=true'], entry['orig ta_all_1s=false']
        assert o1['A_vs_B_differences'] > 0, 'no counterexample found for the original B at VLEN %d' % vlen
        assert o0['A_vs_B_differences'] == 0, 'original B differs from A even with tail-agnostic = old values at VLEN %d' % vlen
        for ta1 in ('true', 'false'):
            assert entry['tu ta_all_1s=' + ta1]['A_vs_B_differences'] == 0, 'B_fixed differs from A at VLEN %d (ta_all_1s=%s)' % (vlen, ta1)
        result['per_vlen'][vlen] = entry
    result['qemu_retries'] = retries
    return result
