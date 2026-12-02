#!/usr/bin/env python3
"""Whole-kernel differential: many (scale, zp, length, content) cases through the unmodified NEON and RVV kernels.
Usage: cases.py OUTJSON.  Compares every element and the 32 guard bytes after the output (must stay 0x5A).
Elements are classified by whether x*scale (float32) is NaN."""
import json, os, struct, subprocess, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'
QA = T + '/qemu-aarch64-static'
QR = T + '/qemu-riscv64-static'

CONFIGS = {}
for O in ('O0', 'O2'):
    CONFIGS['neon_' + O] = [QA, 'bin/neon_' + O]
    for v in (128, 256, 512):
        CONFIGS['rvv%d_%s' % (v, O)] = [QR, '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v, 'bin/rvv_' + O]
        CONFIGS['rvv%d_%s_ta1' % (v, O)] = [QR, '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0,rvv_ta_all_1s=true,rvv_ma_all_1s=true' % v, 'bin/rvv_' + O]

def fb(x): return struct.unpack('<I', struct.pack('<f', x))[0]
def bits2f(b): return struct.unpack('<f', struct.pack('<I', b))[0]

rng = np.random.RandomState(20261107)
SPECIAL = [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000, 0xbf800000, 0x3f000000, 0xbf000000,
           0x3fc00000, 0xbfc00000, 0x40200000, 0xc0200000, 0x42fe0000, 0xc3000000, 0x42ff0000, 0xc3010000, 0x7f7fffff, 0xff7fffff,
           0x7f800000, 0xff800000, 0x4effffff, 0xcf000000, 0x4f000000, 0x47000000, 0x38000000]
NANS = [0x7fc00000, 0xffc00000, 0x7f800001, 0xff800001, 0x7fffffff]
SCALES = [fb(1.0), fb(1 / 0.0235), fb(1 / 127.0), fb(0.5), fb(128.0), 0x00200000, 0x00000001, 0x7e800000, 0x7f7fffff, fb(37.0), fb(1 / 255.0)]
ZPS = [0, 1, -1, 127, -128, 5, -77, 100]
CONTRACT_SC = SCALES
OFF_SC = [fb(1.0)]
OFF_ZP = [128, -129, 300, -300, 32640, 32641, -32640, -32641, 32767, -32768]

def gen_inputs(n, kind, scale_bits):
    if kind == 'rand':
        return rng.randint(0, 2 ** 32, size=n, dtype=np.uint64).astype(np.uint32)
    if kind == 'special':
        pool = np.array(SPECIAL + NANS + SPECIAL, dtype=np.uint32)
        return pool[rng.randint(0, len(pool), size=n)]
    if kind == 'ties':
        # values k+0.5 and neighbours scaled by 1/scale so that x*scale is near a rounding tie / the clamp edges
        s = bits2f(scale_bits)
        ks = rng.randint(-300, 300, size=n)
        v = (ks + 0.5).astype(np.float64)
        v = v + rng.choice([-1, 0, 0, 1], size=n) * 2.0 ** -23 * np.maximum(np.abs(v), 1.0)
        with np.errstate(all='ignore'):
            xs = (v / np.float64(s)).astype(np.float32)
        return xs.view(np.uint32).copy()
    if kind == 'mix':
        a = gen_inputs(n, 'rand', scale_bits)
        b = gen_inputs(n, 'special', scale_bits)
        m = rng.randint(0, 2, size=n).astype(bool)
        return np.where(m, a, b).astype(np.uint32)
    raise ValueError(kind)

def make_cases():
    cases = []   # (scale_bits, zp, in_bits ndarray, tag)
    lengths = list(range(1, 131)) + [191, 192, 255, 256, 257, 1000, 1023, 1025]
    for i, n in enumerate(lengths):
        sc = CONTRACT_SC[i % len(CONTRACT_SC)]
        zp = ZPS[i % len(ZPS)]
        for kind in ('special', 'ties', 'mix'):
            cases.append((sc, zp, gen_inputs(n, kind, sc), 'contract/%s' % kind))
    # NaN-free random data on contract domain across all lengths 1..70 with every zp
    for n in range(1, 71):
        for zp in (-128, 127, 0):
            sc = CONTRACT_SC[n % len(CONTRACT_SC)]
            x = gen_inputs(n, 'rand', sc)
            cases.append((sc, zp, x, 'contract/rand'))
    # outside the contract: zp beyond int8
    for i, zp in enumerate(OFF_ZP):
        for n in (1, 7, 8, 9, 33, 64):
            cases.append((fb(1.0), zp, gen_inputs(n, 'ties', fb(1.0)), 'off-zp'))
            cases.append((fb(1.0), zp, gen_inputs(n, 'mix', fb(1.0)), 'off-zp'))
    # outside the contract: scale 0 / negative / inf / NaN
    for sc in (0x00000000, 0x80000000, fb(-1.0), 0x7f800000, 0xff800000, 0x7fc00000):
        for n in (1, 9, 33):
            cases.append((sc, 5, gen_inputs(n, 'special', sc), 'off-scale'))
    return cases

def write_cases(cases, path):
    with open(path, 'wb') as f:
        f.write(struct.pack('<I', len(cases)))
        for sc, zp, x, _ in cases:
            f.write(struct.pack('<IiI', sc, zp, len(x)))
            f.write(np.asarray(x, dtype='<u4').tobytes())

def run(cfg, inpath, ncases, sizes):
    outpath = inpath + '.' + cfg + '.out'
    last = None
    for attempt in range(8):
        r = subprocess.run(CONFIGS[cfg] + ['cases', inpath, outpath], cwd=HERE, capture_output=True, text=True)
        if r.returncode == 0:
            break
        last = (r.returncode, r.stderr[:200])
    else:
        raise RuntimeError((cfg, last))
    data = open(outpath, 'rb').read()
    outs, pos = [], 0
    for n in sizes:
        outs.append(np.frombuffer(data[pos:pos + n + 32], dtype=np.int8).copy())
        pos += n + 32
    return outs

def main():
    outjson = sys.argv[1]
    cases = make_cases()
    inpath = os.path.join(HERE, 'r1', 'cases.in')
    write_cases(cases, inpath)
    sizes = [len(c[2]) for c in cases]
    res = {cfg: run(cfg, inpath, len(cases), sizes) for cfg in CONFIGS}
    summary = {'cases': len(cases), 'elements': int(sum(sizes)), 'configs': {}, 'compare': {}}
    # guard bytes
    for cfg, outs in res.items():
        bad = sum(1 for o in outs if not np.all(o[len(o) - 32:] == 0x5A))
        summary['configs'][cfg] = {'guard_violations': bad}
    # classify
    def y_is_nan(sc, x):
        with np.errstate(all='ignore'):
            return np.isnan(np.asarray(x, dtype='<u4').view(np.float32) * np.float32(bits2f(sc)))
    def clamp8(v): return max(-128, min(127, v))
    base = 'neon_O2'
    for cfg in CONFIGS:
        agg = {'nonnan_diff_elems': 0, 'nan_elems': 0, 'nan_elems_differing_from_neon': 0, 'cases_with_nonnan_diff': 0, 'by_tag': {}}
        for k, (sc, zp, x, tag) in enumerate(cases):
            n = len(x)
            a = res[base][k][:n]
            b = res[cfg][k][:n]
            nanm = y_is_nan(sc, x)
            d = a != b
            nn = int(np.sum(d & ~nanm))
            agg['nonnan_diff_elems'] += nn
            agg['nan_elems'] += int(np.sum(nanm))
            agg['nan_elems_differing_from_neon'] += int(np.sum(d & nanm))
            if nn:
                agg['cases_with_nonnan_diff'] += 1
                agg['by_tag'][tag] = agg['by_tag'].get(tag, 0) + nn
        summary['compare'][cfg] = agg
    # NaN lanes: NEON must give clamp8(zp), RVV -128 (in every config)
    nan_rule = {}
    for cfg in CONFIGS:
        want_neon = cfg.startswith('neon')
        ok = bad = 0
        for k, (sc, zp, x, tag) in enumerate(cases):
            n = len(x)
            nanm = y_is_nan(sc, x)
            if not nanm.any(): continue
            exp = clamp8(zp) if want_neon else -128
            got = res[cfg][k][:n][nanm]
            ok += int(np.sum(got == exp)); bad += int(np.sum(got != exp))
        nan_rule[cfg] = {'nan_lane_matches_rule': ok, 'nan_lane_violates_rule': bad}
    summary['nan_rule'] = nan_rule
    # all RVV configs identical to each other (any VLEN, tail policy, opt level)?
    ref = [c for c in CONFIGS if c.startswith('rvv')][0]
    summary['rvv_configs_all_identical'] = all(all(np.array_equal(res[c][k], res[ref][k]) for k in range(len(cases))) for c in CONFIGS if c.startswith('rvv'))
    summary['neon_O0_equals_O2'] = all(np.array_equal(res['neon_O0'][k], res['neon_O2'][k]) for k in range(len(cases)))
    json.dump(summary, open(outjson, 'w'), indent=1)
    print(json.dumps(summary, indent=1))
    # a few minimal examples of divergence for Cex.v / report
    ex = []
    for k, (sc, zp, x, tag) in enumerate(cases):
        n = len(x)
        a = res['neon_O2'][k][:n]; b = res['rvv128_O2'][k][:n]
        for i in range(n):
            if a[i] != b[i]:
                ex.append({'tag': tag, 'scale_bits': '%08x' % sc, 'zp': zp, 'n': n, 'i': i, 'x_bits': '%08x' % int(x[i]), 'neon': int(a[i]), 'rvv': int(b[i])})
                break
        if len(ex) >= 40: break
    json.dump(ex, open(outjson + '.examples.json', 'w'), indent=1)

if __name__ == '__main__':
    main()
