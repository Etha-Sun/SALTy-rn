"""C-level counterexample gate (gate `original_inequivalence_c_level`).

The ORIGINAL kernels are built from impl/ (byte-identical to benchmark/XNNPACK @ 867d5a34, re-checked here) and executed:
  A = f32-rmax-neon-u16-acc4.c   aarch64-linux-musl (zig cc), run on qemu-aarch64-static
  B = f32-rmax-avx-u32-acc4.c    native x86-64 -mavx, gcc -O0/-O2 and clang -O0/-O2

Two experiments (the same cases and models as the whole-kernel differential test of the report):
  min_cex   the named counterexample of proof/bridge/Cex/Cex.v: batch = 4, X = [1.0], Init = NaN (0x7fc00000): A = 0x7fc00000, B = 0x3f800000,
            plus two position variants (a NaN in X overwritten by a later finite value, a NaN in the last position)
  diff      1924 deterministic cases (seed 21): per class, A vs B observation mismatches ("numeric equality or both NaN"), bit mismatches and
            NaN-vs-value; A against an exact model (NaN-propagating max, +0 > -0), B against an exact lane-order emulation of MAXPS

Both result files are compared BYTE FOR BYTE with proof/cex/expected/{min_cex,diff_kernels}.json (shipped in the package, pinned in ledger.json).
The gate additionally asserts (independently of the expected files): the named counterexample in every build, all NaN classes mismatch
(nan_init on every case), no mismatch in the NaN-free classes, and both model checks are 0.

dev usage (never from check.py):  python3 proof/lib/cexrun.py --write-expected"""
from pathlib import Path
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys

NAN = 0x7fc00000
ONE = 0x3f800000
NEON_FN = 'xnn_f32_rmax_ukernel__neon_u16_acc4'
AVX_FN = 'xnn_f32_rmax_ukernel__avx_u32_acc4'
BUILDS = ('avx_gcc_O0', 'avx_gcc_O2', 'avx_clang_O0', 'avx_clang_O2')
SPECIAL = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x00000001, 0x80000001,
           0x007fffff, 0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x40490fdb, 0xc2c80000]
NANS = [0x7fc00000, 0xffc00000, 0x7fa00000, 0xffa00000, 0x7fc12345, 0x7f800001]
NAN_CLASSES = ('nan_init', 'nan_lane', 'nan_pos', 'nan_sparse')
CLEAN_CLASSES = ('nonnan', 'neg', 'zero_pos', 'zero_mix', 'zeros', 'zeros_few', 'allnan', 'inf')


def isnan(b):
    return (b & 0x7fffffff) > 0x7f800000


def key(b):
    m = b & 0x7fffffff
    return -m - 1 if b >> 31 else m


def fval_gt(a, b):
    if isnan(a) or isnan(b):
        return False
    if (a & 0x7fffffff) == 0 and (b & 0x7fffffff) == 0:
        return False
    return key(a) > key(b)


def maxps(a, b):
    return a if fval_gt(a, b) else b


def model_b(init, xs):
    n = len(xs)
    v = [[init] * 8 for _ in range(4)]
    i = 0
    while n - i >= 32:
        for k in range(4):
            for l in range(8):
                v[k][l] = maxps(v[k][l], xs[i + 8 * k + l])
        i += 32
    v0 = [maxps(v[0][l], v[1][l]) for l in range(8)]
    v2 = [maxps(v[2][l], v[3][l]) for l in range(8)]
    v0 = [maxps(v0[l], v2[l]) for l in range(8)]
    while n - i >= 8:
        v0 = [maxps(v0[l], xs[i + l]) for l in range(8)]
        i += 8
    while i < n:
        v0 = [maxps(v0[l], xs[i]) for l in range(8)]
        i += 1
    a = [maxps(v0[l], v0[l + 4]) for l in range(4)]
    a = [maxps(a[0], a[2]), maxps(a[1], a[3])]
    return maxps(a[0], a[1])


def model_a(xs):
    if any(isnan(x) for x in xs):
        return NAN
    return max(xs, key=key)


def mk_cases(seed=21):
    rng = random.Random(seed)
    cases = []

    def rnd(nan_p):
        r = rng.random()
        if r < nan_p:
            return rng.choice(NANS)
        if r < nan_p + 0.35:
            return rng.choice(SPECIAL)
        v = rng.getrandbits(32)
        while nan_p == 0.0 and isnan(v):
            v = rng.getrandbits(32)
        return v
    sizes = list(range(1, 100)) + [127, 128, 129, 130, 131, 159, 160, 161, 191, 192, 193, 255, 256, 257, 258, 259, 300, 383, 384, 385,
                                   511, 512, 513, 514, 515, 600, 777, 1000]
    for n in sizes:
        for cls, p in (('nonnan', 0.0), ('nan_sparse', 0.04)):
            for _rep in range(4 if n < 100 else 2):
                inp = [rnd(p) for _ in range(n)]
                init = rnd(0.0) if cls == 'nonnan' else rnd(0.1)
                cases.append((cls, n, init, inp))
        cases.append(('nan_init', n, rng.choice(NANS), [rnd(0.0) for _ in range(n)]))
        cases.append(('allnan', n, rng.choice(NANS), [rng.choice(NANS) for _ in range(n)]))
        cases.append(('zeros', n, rng.choice([0, 0x80000000]), [rng.choice([0, 0x80000000]) for _ in range(n)]))
        cases.append(('zeros_few', n, rng.choice([0, 0x80000000]), [rng.choice([0, 0x80000000, 0xbf800000, 0xff800000]) for _ in range(n)]))
        cases.append(('neg', n, 0xff800000, [rnd(0.0) | 0x80000000 for _ in range(n)]))
        cases.append(('inf', n, rng.choice([0xff800000, 0x7f800000, 0]),
                      [rng.choice([0x7f800000, 0xff800000, 0x3f800000, 0, 0x80000000]) for _ in range(n)]))
    for n in (1, 2, 5, 8, 9, 17, 33, 65, 129, 257):
        for pos in sorted({0, n // 2, n - 1}):
            for nanv in (0x7fc00000, 0xffc00000):
                inp = [rng.choice(SPECIAL[2:]) for _ in range(n)]
                inp[pos] = nanv
                cases.append(('nan_pos', n, 0xff800000, inp))
    for n in (16, 40, 64):
        for pos in range(n):
            inp = [0xbf800000] * n
            inp[pos] = 0x7fc00000
            cases.append(('nan_lane', n, 0xff800000, inp))
    for n in (1, 2, 3, 8, 16, 32, 33, 40):
        for pos in sorted({0, n // 2, n - 1}):
            for zz in (0, 0x80000000):
                inp = [0xbf800000] * n
                inp[pos] = zz
                cases.append(('zero_pos', n, 0xff800000, inp))
                inp = [zz] * n
                inp[pos] = 0x80000000 ^ zz
                cases.append(('zero_mix', n, zz, inp))
    return cases


MIN_CASES = [('n1_init_nan', NAN, [ONE]),
             ('n2_nan_then_finite', 0xff800000, [NAN, ONE]),
             ('n2_nan_last', 0xff800000, [ONE, NAN])]


def pack(cases):
    out = bytearray()
    for _c, n, init, inp in cases:
        out += struct.pack('<II', n, init) + struct.pack('<%dI' % n, *inp)
    return bytes(out)


def obs_eq(x, y):
    if isnan(x) and isnan(y):
        return True
    if isnan(x) or isnan(y):
        return False
    if (x & 0x7fffffff) == 0 and (y & 0x7fffffff) == 0:
        return True
    return x == y


def run_exec(cmd, data, retries=4):
    """cmd with binary stdin/stdout; retried (QEMU 7.2 has sporadic segfaults, recorded)."""
    last = None
    for attempt in range(1, retries + 1):
        p = subprocess.run([str(c) for c in cmd], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=1800)
        if p.returncode == 0:
            return struct.unpack('<%dI' % (len(p.stdout) // 4), p.stdout), attempt
        last = p
    raise RuntimeError('%s failed %d times: rc=%d %s' % (cmd, retries, last.returncode, last.stderr[:300]))


def build_all(pkg, out, tools_dir, repo, stub):
    """Build the unmodified impl/ kernels; returns {name: executable}."""
    out.mkdir(parents=True, exist_ok=True)
    harness = out / 'harness.c'
    harness.write_bytes((pkg / 'proof/cex/harness.c').read_bytes())
    xnn = repo / 'benchmark/XNNPACK'
    neon_src = pkg / 'impl/f32-rmax-neon-u16-acc4.c'
    avx_src = pkg / 'impl/f32-rmax-avx-u32-acc4.c'
    for src, name in ((neon_src, 'f32-rmax-neon-u16-acc4.c'), (avx_src, 'f32-rmax-avx-u32-acc4.c')):
        assert src.read_bytes() == (xnn / 'src/f32-rminmax/gen' / name).read_bytes(), 'not the original XNNPACK kernel: ' + name
    inc = ['-I', str(xnn), '-I', str(xnn / 'include'), '-I', str(stub)]
    env = dict(os.environ)
    exes = {}
    exes['neon'] = out / 'neon.elf'
    cmd = [str(Path(tools_dir) / 'ziglang/zig'), 'cc', '-target', 'aarch64-linux-musl', '-O2', '-static', *inc,
           '-DKERNEL=' + NEON_FN, str(neon_src), str(harness), '-o', str(exes['neon'])]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=900)
    assert r.returncode == 0, 'NEON build failed:\n' + r.stderr[-2000:]
    for name in BUILDS:
        cc = 'gcc' if 'gcc' in name else 'clang'
        opt = '-O0' if name.endswith('O0') else '-O2'
        exes[name] = out / (name + '.elf')
        cmd = [cc, opt, '-mavx', *inc, '-DKERNEL=' + AVX_FN, str(avx_src), str(harness), '-o', str(exes[name])]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
        assert r.returncode == 0, name + ' build failed:\n' + r.stderr[-2000:]
    return exes


def hx(v):
    return '%08x' % v


def experiments(pkg, out, tools_dir, repo, stub):
    exes = build_all(pkg, out, tools_dir, repo, stub)
    qemu = Path(tools_dir) / 'qemu-aarch64-static'
    attempts = {}
    # ---- min_cex
    data = pack([(n, len(x), i, x) for n, i, x in MIN_CASES])
    res, attempts['min_neon'] = run_exec([qemu, exes['neon']], data)
    minres = {'A_neon_qemu': [hx(v) for v in res]}
    for b in BUILDS:
        res, _ = run_exec([exes[b]], data)
        minres[b] = [hx(v) for v in res]
    minres['cases'] = [[n, hx(i), [hx(v) for v in x]] for n, i, x in MIN_CASES]
    # ---- whole-kernel differential
    cases = mk_cases()
    data = pack(cases)
    a, attempts['diff_neon'] = run_exec([qemu, exes['neon']], data)
    bad_a = 0
    for i, (_c, _n, init, inp) in enumerate(cases):
        e = model_a([init] + inp)
        ok = (isnan(e) and isnan(a[i])) or (not isnan(e) and a[i] == e)
        bad_a += 0 if ok else 1
    diff = {'ncases': len(cases), 'A_model_mismatch': bad_a, 'B': {}}
    cex = []
    classes = sorted({c[0] for c in cases})
    for name in BUILDS:
        b, _ = run_exec([exes[name]], data)
        bad_model = 0
        for i, cs in enumerate(cases):
            m = model_b(cs[2], cs[3])
            if b[i] != m and not (isnan(b[i]) and isnan(m)):
                bad_model += 1
        stat = {'B_vs_model_bad': bad_model}
        for cls in classes:
            idx = [i for i, c in enumerate(cases) if c[0] == cls]
            stat[cls] = {'n': len(idx),
                         'A_vs_B_obs_mismatch': sum(1 for i in idx if not obs_eq(a[i], b[i])),
                         'A_vs_B_bit_mismatch': sum(1 for i in idx if a[i] != b[i] and not (isnan(a[i]) and isnan(b[i]))),
                         'A_vs_B_nan_vs_value': sum(1 for i in idx if isnan(a[i]) != isnan(b[i]))}
        diff['B'][name] = stat
        if name == 'avx_gcc_O2':
            for i, (c, n, init, inp) in enumerate(cases):
                if not obs_eq(a[i], b[i]) and len(cex) < 8 and n <= 9:
                    cex.append({'class': c, 'n': n, 'init': hx(init), 'input': [hx(x) for x in inp], 'A': hx(a[i]), 'B': hx(b[i])})
    diff['sample_counterexamples'] = cex
    return minres, diff, attempts


def dump(obj):
    return json.dumps(obj, indent=1) + '\n'


def assertions(pkg, minres, diff):
    """Independent of the expected files."""
    cex = (pkg / 'proof/bridge/Cex/Cex.v').read_text()
    assert int(re.search(r'Definition nan_bits : Z := (\d+)\.', cex).group(1)) == NAN
    assert int(re.search(r'Definition one_bits : Z := (\d+)\.', cex).group(1)) == ONE
    assert minres['A_neon_qemu'] == ['7fc00000', '7fc00000', '7fc00000'], minres['A_neon_qemu']
    for b in BUILDS:
        # named counterexample of Cex.v: n = 1, Init = NaN, X = [1.0]: A = NaN, B = 1.0
        assert minres[b][0] == '3f800000', (b, minres[b])
        assert minres[b][1] == '3f800000' and minres[b][2] == '7fc00000', (b, minres[b])
    assert diff['ncases'] == 1924 and diff['A_model_mismatch'] == 0
    for b in BUILDS:
        s = diff['B'][b]
        assert s['B_vs_model_bad'] == 0, b
        assert s['nan_init']['A_vs_B_obs_mismatch'] == s['nan_init']['n'] == 127, b
        for cls in NAN_CLASSES:
            assert s[cls]['A_vs_B_obs_mismatch'] > 0 and s[cls]['A_vs_B_obs_mismatch'] == s[cls]['A_vs_B_nan_vs_value'], (b, cls)
        for cls in CLEAN_CLASSES:
            assert s[cls]['A_vs_B_obs_mismatch'] == 0, (b, cls)
    assert diff['sample_counterexamples'], 'no counterexample sample'


def run_gate(pkg, run, tools_dir, repo, stub):
    out = run / 'cex-c-level'
    minres, diff, attempts = experiments(pkg, out, tools_dir, repo, stub)
    min_text, diff_text = dump(minres), dump(diff)
    (out / 'min_cex.json').write_text(min_text)
    (out / 'diff_kernels.json').write_text(diff_text)
    assert min_text.encode() == (pkg / 'proof/cex/expected/min_cex.json').read_bytes(), 'min_cex.json differs from the shipped expected file'
    assert diff_text.encode() == (pkg / 'proof/cex/expected/diff_kernels.json').read_bytes(), 'diff_kernels.json differs from the shipped expected file'
    assertions(pkg, minres, diff)
    return {'builds': ['neon (aarch64-linux-musl, zig cc, qemu-aarch64-static)'] + list(BUILDS), 'qemu_attempts': attempts,
            'witness': {'A': minres['A_neon_qemu'][0], **{b: minres[b][0] for b in BUILDS}},
            'diff_cases': diff['ncases'],
            'nan_init_mismatch_per_build': {b: diff['B'][b]['nan_init']['A_vs_B_obs_mismatch'] for b in BUILDS},
            'expected_files': ['proof/cex/expected/min_cex.json', 'proof/cex/expected/diff_kernels.json']}


if __name__ == '__main__':
    assert sys.argv[1:] == ['--write-expected']
    import tempfile
    pkg = Path(__file__).resolve().parents[2]
    repo = next(p for p in pkg.parents if (p / 'tools/rvv_ptr_lower/rvv_ptr_lower.py').is_file())
    tools_dir = repo / 'research/sol-pipeline-comparison-20261030/tools'
    stub = pkg / 'tools-vendor/root/tools/rvv_ptr_lower/stub-include'
    d = Path(tempfile.mkdtemp(prefix='cex-', dir=os.environ.get('TMPDIR')))
    minres, diff, attempts = experiments(pkg, d, tools_dir, repo, stub)
    assertions(pkg, minres, diff)
    (pkg / 'proof/cex/expected').mkdir(exist_ok=True)
    (pkg / 'proof/cex/expected/min_cex.json').write_text(dump(minres))
    (pkg / 'proof/cex/expected/diff_kernels.json').write_text(dump(diff))
    print('written; attempts', attempts)
