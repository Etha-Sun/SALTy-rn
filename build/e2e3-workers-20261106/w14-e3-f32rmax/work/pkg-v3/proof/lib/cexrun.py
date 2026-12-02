"""C-level counterexample gate: the ORIGINAL kernels (impl/, unmodified) are built for AArch64 and RISC-V and run on QEMU
(qemu-aarch64 for A; qemu-riscv64 for B at VLEN 128/256/512 x rvv_ta_all_1s false/true).  The gate asserts

  * the witness of proof/bridge/Cex/Cex.v (batch = 4, X = [1.0], Init = NaN 0x7fc00000): A writes exactly nan_bits, B writes exactly
    one_bits, in every RVV configuration, so the outputs are not outputs_related (same bits, or both NaN);
  * every case with a NaN and at least one non-NaN operand: A writes a NaN, B a non-NaN (not related);
  * every case without any NaN: the outputs are related (control: the harness and the observation are sound);
  * the QEMU results equal proof/cex/expected_results.json byte for byte (results shipped in the package).

dev usage (never from check.py):  python3 proof/lib/cexrun.py --write-expected  (regenerates proof/cex/expected_results.json)"""
from pathlib import Path
import json
import os
import random
import re
import subprocess
import sys

NAN = 0x7fc00000
ONE = 0x3f800000
MINF = 0xff800000
SPECIAL = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x00000001, 0x80000001,
           0x007fffff, 0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x40490fdb, 0xc2c80000]
NANS = [0x7fc00000, 0xffc00000, 0x7fa00000, 0xffa00000, 0x7fc12345, 0x7f800001]
VLENS = (128, 256, 512)


def is_nan(b):
    return (b & 0x7fffffff) > 0x7f800000


def related(a, b):
    return a == b or (is_nan(a) and is_nan(b))


def make_cases():
    """[(class, init, X)] -- deterministic (seeded)."""
    rng = random.Random(14)

    def finite():
        r = rng.random()
        if r < 0.35:
            return rng.choice(SPECIAL)
        v = rng.getrandbits(32)
        while is_nan(v):
            v = rng.getrandbits(32)
        return v

    cases = [('witness', NAN, [ONE])]
    sizes = [1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 130, 191, 192, 193, 257, 300]
    for n in sizes:
        cases.append(('nan_init', rng.choice(NANS), [finite() for _ in range(n)]))
        for pos in sorted({0, n // 2, n - 1}):
            xs = [finite() for _ in range(n)]
            xs[pos] = rng.choice(NANS)
            cases.append(('nan_input', MINF, xs))
        cases.append(('allnan', rng.choice(NANS), [rng.choice(NANS) for _ in range(n)]))
        for _ in range(2):
            cases.append(('control', finite(), [finite() for _ in range(n)]))
        cases.append(('control', rng.choice([0, 0x80000000]), [rng.choice([0, 0x80000000]) for _ in range(n)]))
    return cases


def case_lines(cases):
    return ''.join('%x %x %s\n' % (len(xs), init, ' '.join('%x' % x for x in xs)) for _c, init, xs in cases)


def build(tools_dir, out, target, extra, kernel_src, kernel, includes, tag, env):
    exe = out / (tag + '.elf')
    cc = [str(Path(tools_dir) / 'ziglang/zig'), 'cc', '-target', target, *extra, '-O2', '-static']
    for inc in includes:
        cc += ['-I', str(inc)]
    cc += ['-DKERNEL=' + kernel, str(kernel_src), str(out.parent / 'harness.c'), '-o', str(exe)]
    r = subprocess.run(cc, env=env, capture_output=True, text=True, timeout=900)
    if r.returncode:
        raise RuntimeError('cex harness compile failed (%s):\n%s' % (tag, r.stderr[-2000:]))
    return exe


def run_qemu(qemu, args, exe, stdin, retries=4):
    last = None
    for attempt in range(1, retries + 1):
        r = subprocess.run([str(qemu), *args, str(exe)], input=stdin, capture_output=True, text=True, timeout=1800)
        if r.returncode == 0:
            return [int(x, 16) for x in r.stdout.split()], attempt
        last = r
    raise RuntimeError('QEMU run failed %d times: rc=%d\n%s' % (retries, last.returncode, last.stderr[-1000:]))


def run_all(pkg, out, tools_dir, repo, stub):
    out.mkdir(parents=True, exist_ok=True)
    (out.parent / 'harness.c').write_bytes((pkg / 'proof/cex/harness.c').read_bytes())
    env = dict(os.environ)
    env['ZIG_GLOBAL_CACHE_DIR'] = str(out.parent / 'zig-cache-global')
    env['ZIG_LOCAL_CACHE_DIR'] = str(out.parent / 'zig-cache-local')
    xnn = repo / 'benchmark/XNNPACK'
    includes = [xnn, xnn / 'include', stub]
    cases = make_cases()
    stdin = case_lines(cases)
    tools = Path(tools_dir)
    results = {'cases': [{'class': c, 'init': init, 'n': len(xs), 'x0': xs[0]} for c, init, xs in cases], 'A': {}, 'B': {}}
    retries = {}
    exe = build(tools, out, 'aarch64-linux-musl', [], pkg / 'impl/f32-rmax-neon-u16-acc4.c',
                'xnn_f32_rmax_ukernel__neon_u16_acc4', includes, 'neon', env)
    results['A']['qemu-aarch64'], retries['A'] = run_qemu(tools / 'qemu-aarch64-static', [], exe, stdin)
    exe = build(tools, out, 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v'], pkg / 'impl/f32-rmax-rvv-u8v.c',
                'xnn_f32_rmax_ukernel__rvv_u8v', includes, 'rvv', env)
    for v in VLENS:
        for ta in ('false', 'true'):
            key = 'qemu-riscv64 vlen=%d rvv_ta_all_1s=%s' % (v, ta)
            results['B'][key], retries[key] = run_qemu(
                tools / 'qemu-riscv64-static', ['-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=%s' % (v, ta)], exe, stdin)
    (out / 'raw_results.json').write_text(json.dumps(results, indent=1) + '\n')
    return cases, results, retries


def check(pkg, cases, results, retries):
    cex = (pkg / 'proof/bridge/Cex/Cex.v').read_text()
    nan_bits = int(re.search(r'Definition nan_bits : Z := (\d+)\.', cex).group(1))
    one_bits = int(re.search(r'Definition one_bits : Z := (\d+)\.', cex).group(1))
    assert (nan_bits, one_bits) == (NAN, ONE), 'Cex.v witness constants differ from the C-level witness'
    a = results['A']['qemu-aarch64']
    assert len(a) == len(cases), 'NEON: wrong number of results'
    summary = {'cases': len(cases), 'qemu_attempts': retries, 'classes': {}, 'witness': {}}
    for key, b in results['B'].items():
        assert len(b) == len(cases), key + ': wrong number of results'
        tally = summary['classes'].setdefault(key, {})
        for (cls, init, xs), ra, rb in zip(cases, a, b):
            nans = is_nan(init) or any(is_nan(x) for x in xs)
            clean = not nans or (cls == 'allnan')
            if cls == 'witness':
                # the witness of Cex.v: neon_result = nan_bits (model tail_red), rvv_result = one_bits (model vredmax_val)
                assert ra == nan_bits and rb == one_bits, 'witness %s: A=%08x B=%08x' % (key, ra, rb)
                assert not related(ra, rb)
                summary['witness'][key] = {'A': '%08x' % ra, 'B': '%08x' % rb}
            elif cls in ('nan_init', 'nan_input'):
                assert is_nan(ra) and not is_nan(rb) and not related(ra, rb), \
                    '%s %s n=%d: A=%08x B=%08x (expected NaN vs non-NaN)' % (key, cls, len(xs), ra, rb)
            elif cls == 'allnan':
                assert is_nan(ra) and is_nan(rb) and related(ra, rb), '%s allnan: A=%08x B=%08x' % (key, ra, rb)
            else:
                assert not nans and related(ra, rb) and ra == rb, '%s control n=%d: A=%08x B=%08x' % (key, len(xs), ra, rb)
            tally[cls] = tally.get(cls, 0) + 1
    return summary


def run_gate(pkg, run, tools_dir, repo, stub):
    cases, results, retries = run_all(pkg, run / 'cex' / 'bin', tools_dir, repo, stub)
    expected = json.loads((pkg / 'proof/cex/expected_results.json').read_text())
    assert results == expected, 'QEMU results differ from proof/cex/expected_results.json'
    return check(pkg, cases, results, retries)


if __name__ == '__main__':
    assert sys.argv[1:] == ['--write-expected']
    import tempfile
    pkg = Path(__file__).resolve().parents[2]
    repo = next(p for p in pkg.parents if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file())
    tools_dir = repo / 'research/sol-pipeline-comparison-20261030/tools'
    stub = pkg / 'tools-vendor/tools/rvv_ptr_lower/stub-include'
    d = Path(tempfile.mkdtemp(prefix='cex-', dir=os.environ.get('TMPDIR')))
    cases, results, retries = run_all(pkg, d / 'bin', tools_dir, repo, stub)
    print(json.dumps(check(pkg, cases, results, retries), indent=1))
    (pkg / 'proof/cex/expected_results.json').write_text(json.dumps(results, indent=1) + '\n')
