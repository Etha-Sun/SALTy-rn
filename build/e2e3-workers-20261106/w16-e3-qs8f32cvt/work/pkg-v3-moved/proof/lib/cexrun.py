"""C-level counterexample gate: the ORIGINAL kernels (impl/, unmodified, byte-identical to the pinned XNNPACK files, checked by the
identity gate) are built and run: A = qs8-f32-vcvt-neon-u32.c for AArch64 on qemu-aarch64, B = qs8-f32-vcvt-avx2-u16.c natively
(gcc -mavx2).  The gate asserts

  * witnesses (zero_point outside [-32640, 32640], x = -128, scale = 1.0, batch 1): A and B write different, non-NaN floats
    (not outputs_related: not numerically equal, not both NaN); the exact bits are recorded below;
  * every zero_point outside [-32640, 32640] with the whole int8 range as input: at least one lane is not related;
  * every zero_point inside [-32640, 32640] (also with Inf/NaN/subnormal/negative scales, all int8 x, tail lengths): all lanes
    are related (control: harness and observation are sound; this is also the agreement range reported in REPORT.md);
  * the results equal proof/cex/expected_results.json byte for byte (results shipped in the package).

dev usage (never from check.py):  python3 proof/lib/cexrun.py --write-expected  (regenerates proof/cex/expected_results.json)"""
from pathlib import Path
import json
import os
import random
import subprocess
import sys

ONE = 0x3f800000
# the two witnesses: (zero_point, x, A = NEON bits, B = AVX2 bits)
WITNESSES = [(-2147483647, -128, 0xc3010000, 0x4effffff),
             (32641, -128, 0x46fffe00, 0xc7000100),
             (-32768, 0, 0xc7000000, 0x47000000)]
WIDE_ZP = [-2147483648, -2147483647, -1000000, -65536, -65535, -40000, -32769, -32768, -32767, -32641,
           32641, 32767, 32768, 32769, 40000, 65535, 65536, 65537, 1000000, 2147483647]
IN_ZP = [-32640, -32639, -20000, -4096, -1000, -300, -129, -128, -127, -64, -1, 0, 1, 64, 126, 127, 128, 129, 300, 1000, 4096, 20000, 32639, 32640]
SCALES = [0x3f800000, 0xbf800000, 0x3f000000, 0x3dcccccd, 0x3b808081, 0x40490fdb, 0x00000001, 0x007fffff, 0x00800000,
          0x7149f2ca, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7fc00001, 0x7f800001,
          0x00000000, 0x80000000, 0x80000001]
LO, HI = -32640, 32640


def is_nan(b):
    return (b & 0x7fffffff) > 0x7f800000


def related(a, b):
    return a == b or (is_nan(a) and is_nan(b)) or (not is_nan(a) and not is_nan(b) and (a | b) & 0x7fffffff == 0)


def make_cases():
    """[(class, zp, scale_bits, X)] -- deterministic (seeded); X are int8 values."""
    rng = random.Random(16)
    allx = list(range(-128, 128))
    cases = []
    for zp, x, _a, _b in WITNESSES:
        cases.append(('witness', zp, ONE, [x]))
    for zp in WIDE_ZP:
        cases.append(('wide', zp, ONE, allx))
        cases.append(('wide', zp, rng.choice([0x3f000000, 0x40490fdb, 0xbf800000]), allx))
    for zp in IN_ZP:
        for sc in rng.sample(SCALES, 4):
            cases.append(('agree', zp, sc, allx))
    for n in list(range(1, 40)) + [63, 64, 65, 100]:
        cases.append(('agree', rng.choice(IN_ZP), rng.choice(SCALES), [rng.randrange(-128, 128) for _ in range(n)]))
        cases.append(('int8', rng.randrange(-128, 128), rng.choice(SCALES), [rng.randrange(-128, 128) for _ in range(n)]))
    return cases


def case_lines(cases):
    return ''.join('%x %d %x %s\n' % (len(xs), zp, sc, ' '.join('%x' % (x & 0xff) for x in xs)) for _c, zp, sc, xs in cases)


def parse(text, cases):
    rows = [[int(v, 16) for v in line.split()] for line in text.splitlines()]
    assert len(rows) == len(cases), 'wrong number of result lines'
    for row, (_c, _zp, _sc, xs) in zip(rows, cases):
        assert len(row) == len(xs), 'wrong number of lanes'
    return rows


def run_all(pkg, out, tools_dir, repo, stub):
    out.mkdir(parents=True, exist_ok=True)
    (out.parent / 'harness.c').write_bytes((pkg / 'proof/cex/harness.c').read_bytes())
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(out.parent / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(out.parent / 'zig-cache-local')
    xnn = repo / 'benchmark/XNNPACK'
    inc = ['-I', str(xnn), '-I', str(xnn / 'include'), '-I', str(stub)]
    cases = make_cases()
    stdin = case_lines(cases)
    tools = Path(tools_dir)
    harness = str(out.parent / 'harness.c')
    neon_src = pkg / 'impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c'
    x86_src = pkg / 'impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c'
    neon = out / 'neon.elf'
    r = subprocess.run([str(tools / 'ziglang/zig'), 'cc', '-target', 'aarch64-linux-musl', '-O2', '-ffp-contract=off', '-static', *inc,
                        '-DKERNEL=xnn_qs8_f32_vcvt_ukernel__neon_u32', str(neon_src), harness, '-o', str(neon)],
                       env=env, capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('cex NEON compile failed:\n' + r.stderr[-2000:])
    x86 = out / 'x86.elf'
    r = subprocess.run(['gcc', '-O2', '-mavx2', '-ffp-contract=off', *inc, '-DKERNEL=xnn_qs8_f32_vcvt_ukernel__avx2_u16',
                        str(x86_src), harness, '-o', str(x86)], capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('cex x86 compile failed:\n' + r.stderr[-2000:])
    attempts = {}
    last = None
    for attempt in range(1, 5):   # qemu-user occasionally segfaults on a loaded machine (rc != 0); results are deterministic
        r = subprocess.run([str(tools / 'qemu-aarch64-static'), str(neon)], input=stdin, capture_output=True, text=True, timeout=1800)
        if r.returncode == 0:
            break
        last = r
    else:
        raise RuntimeError('qemu-aarch64 failed 4 times: rc=%d\n%s' % (last.returncode, last.stderr[-1000:]))
    attempts['A'] = attempt
    a_text = r.stdout
    r = subprocess.run([str(x86)], input=stdin, capture_output=True, text=True, timeout=1800)
    if r.returncode:
        raise RuntimeError('x86 run failed: rc=%d\n%s' % (r.returncode, r.stderr[-1000:]))
    attempts['B'] = 1
    results = {'cases': [{'class': c, 'zero_point': zp, 'scale': sc, 'n': len(xs)} for c, zp, sc, xs in cases],
               'A_qemu_aarch64': parse(a_text, cases), 'B_native_avx2': parse(r.stdout, cases)}
    (out / 'raw_results.json').write_text(json.dumps(results, indent=1) + '\n')
    return cases, results, attempts


def check(cases, results, attempts):
    a, b = results['A_qemu_aarch64'], results['B_native_avx2']
    summary = {'cases': len(cases), 'attempts': attempts, 'classes': {}, 'witness': []}
    for (cls, zp, sc, xs), ra, rb in zip(cases, a, b):
        lanes_related = [related(x, y) for x, y in zip(ra, rb)]
        tally = summary['classes'].setdefault(cls, {'cases': 0, 'lanes': 0, 'unrelated_lanes': 0, 'nan_payload_only_lanes': 0})
        tally['cases'] += 1
        tally['lanes'] += len(ra)
        tally['unrelated_lanes'] += lanes_related.count(False)
        tally['nan_payload_only_lanes'] += sum(1 for x, y in zip(ra, rb) if x != y and related(x, y))
        if cls == 'witness':
            assert not any(lanes_related) and not is_nan(ra[0]) and not is_nan(rb[0]), 'witness zp=%d: A=%08x B=%08x' % (zp, ra[0], rb[0])
            for w in WITNESSES:
                if w[0] == zp and w[2] is not None:
                    assert (ra[0], rb[0]) == (w[2], w[3]), 'witness zp=%d: A=%08x B=%08x' % (zp, ra[0], rb[0])
            summary['witness'].append({'zero_point': zp, 'x': xs[0], 'A_neon': '%08x' % ra[0], 'B_avx2': '%08x' % rb[0]})
        elif cls == 'wide':
            assert not all(lanes_related), 'wide zp=%d scale=%08x: all lanes related (expected a difference)' % (zp, sc)
            assert not (LO <= zp <= HI)
        else:
            assert all(lanes_related), '%s zp=%d scale=%08x n=%d: unrelated lane (A=%s B=%s)' % (cls, zp, sc, len(xs), ra, rb)
            assert LO <= zp <= HI
    return summary


def run_gate(pkg, run, tools_dir, repo, stub):
    cases, results, attempts = run_all(pkg, run / 'cex' / 'bin', tools_dir, repo, stub)
    expected = json.loads((pkg / 'proof/cex/expected_results.json').read_text())
    assert results == expected, 'C-level results differ from proof/cex/expected_results.json'
    return check(cases, results, attempts)


if __name__ == '__main__':
    assert sys.argv[1:] == ['--write-expected']
    import tempfile
    pkg = Path(__file__).resolve().parents[2]
    repo = next(p for p in pkg.parents if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file())
    tools_dir = repo / 'research/sol-pipeline-comparison-20261030/tools'
    stub = pkg / 'tools-vendor/root/tools/rvv_ptr_lower/stub-include'
    d = Path(tempfile.mkdtemp(prefix='cex-', dir=os.environ.get('TMPDIR')))
    cases, results, attempts = run_all(pkg, d / 'bin', tools_dir, repo, stub)
    print(json.dumps(check(cases, results, attempts), indent=1))
    (pkg / 'proof/cex/expected_results.json').write_text(json.dumps(results, indent=1) + '\n')
