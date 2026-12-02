#!/usr/bin/env python3
"""NEON u32 (qemu-aarch64) vs AVX2 u16 (native) differential test for qs8-f32-vcvt.

Usage: run_diff.py --out DIR [--seed N]
Writes DIR/{cases_*.bin, out_*.txt, result.json}.  Observation relation: numeric equality or both NaN.
Reference ("exact") semantics: float32(x - zp) * scale, IEEE binary32 RNE, with x - zp computed in Z.
"""
import argparse, json, os, random, struct, subprocess, sys
import numpy as np

W = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools"
QEMU = TOOLS + "/qemu-aarch64-static"
BIN = os.path.join(W, "difftest", "bin")

SPECIAL_SCALES = [0x3F800000, 0xBF800000, 0x3F000000, 0x3DCCCCCD, 0x3B808081, 0x40490FDB,
                  0x00000001, 0x007FFFFF, 0x00800000, 0x000F4240, 0x7149F2CA, 0x7F7FFFFF, 0xFF7FFFFF,
                  0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7FC00001, 0x7F800001, 0xFF800001,
                  0x00000000, 0x80000000, 0x80000001, 0x7F000000, 0x0F000000]
WIDE_ZP = [-2147483647, -65536, -65535, -40000, -32769, -32768, -32767, -32641, -32640, -32639, -1000, -256,
           -129, 128, 129, 255, 256, 1000, 32639, 32640, 32641, 32767, 32768, 32769, 40000, 65535, 65536,
           65537, 2147483647]


def f32(bits):
    return struct.unpack("<f", struct.pack("<I", bits & 0xFFFFFFFF))[0]


def rand_scale(rng):
    k = rng.random()
    if k < 0.15:  # subnormal
        return rng.getrandbits(23) | (rng.getrandbits(1) << 31)
    if k < 0.25:  # huge
        return (rng.randrange(0xE0, 0xFF) << 23) | rng.getrandbits(23) | (rng.getrandbits(1) << 31)
    if k < 0.3:
        return (rng.randrange(0xFF, 0x100) << 23) | rng.getrandbits(23) | (rng.getrandbits(1) << 31)  # inf/nan
    return (rng.randrange(1, 0xFF) << 23) | rng.getrandbits(23) | (rng.getrandbits(1) << 31)


def gen_cases(seed):
    rng = random.Random(seed)
    cats = {}
    full = bytes((i - 128) & 0xFF for i in range(256))
    scales = list(SPECIAL_SCALES) + [rand_scale(rng) for _ in range(40)]
    # A: exhaustive int8 zp x scales, all 256 inputs
    cats["A_exhaustive_zp_int8"] = [(zp, s, full) for zp in range(-128, 128) for s in scales]
    # B: zero points outside int8 (counterexample region), all inputs
    cats["B_wide_zp"] = [(zp, s, full) for zp in WIDE_ZP for s in scales[:25] + scales[25:35]]
    # B2: random int32 zero points
    cats["B2_random_zp32"] = [(rng.randrange(-2**31 + 1, 2**31), rand_scale(rng), full) for _ in range(2000)]
    # C: tails, all batch sizes 1..80 and some larger, random content, int8 zp
    c = []
    lens = list(range(1, 81)) + [95, 96, 97, 127, 128, 129, 255, 256, 257, 300]
    for n in lens:
        for rep in range(40):
            zp = rng.randrange(-128, 128) if rep % 2 == 0 else rng.choice([-128, -127, -1, 0, 1, 126, 127])
            s = rng.choice(scales)
            data = bytes(rng.randrange(256) for _ in range(n)) if rep % 3 else bytes(((i * 7 + rep) & 0xFF) for i in range(n))
            c.append((zp, s, data))
    cats["C_tails"] = c
    # D: tails with wide zp
    d = []
    for n in list(range(1, 41)):
        for zp in [128, 255, 32640, 32641, -32640, -32641, 40000]:
            d.append((zp, rng.choice(scales), bytes(rng.randrange(256) for _ in range(n))))
    cats["D_tails_wide_zp"] = d
    return cats


def write_cases(path, cases):
    with open(path, "wb") as f:
        f.write(struct.pack("<I", len(cases)))
        for zp, s, data in cases:
            f.write(struct.pack("<iII", zp, s, len(data)))
            f.write(data + b"\0" * ((-len(data)) % 4))


def run(binname, casepath, neon):
    cmd = ([QEMU] if neon else []) + [os.path.join(BIN, binname), casepath]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit("run failed %s rc=%d %s" % (cmd, r.returncode, r.stderr[:500]))
    return [line.split() for line in r.stdout.strip().split("\n")]


def related(a, b):
    fa, fb = f32(a), f32(b)
    if fa != fa and fb != fb:
        return True
    return fa == fb


def ref_out(zp, sbits, data):
    s = np.float32(f32(sbits))
    out = []
    with np.errstate(all="ignore"):
        for x in data:
            xs = x - 256 if x >= 128 else x
            v = np.float32(xs - zp) * s
            out.append(struct.unpack("<I", struct.pack("<f", v))[0])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--seed", type=int, default=20261107)
    ap.add_argument("--no-ref", action="store_true")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    cats = gen_cases(a.seed)
    result = {"seed": a.seed, "categories": {}}
    cex = []
    runners = [("avx2_gcc_O0", False), ("avx2_gcc_O2", False), ("avx2_clang_O0", False), ("avx2_clang_O2", False),
               ("neon_zig_O0", True), ("neon_zig_O2", True)]
    for cat, cases in cats.items():
        path = os.path.join(a.out, "cases_%s.bin" % cat)
        write_cases(path, cases)
        outs = {name: run(name, path, neon) for name, neon in runners}
        st = {"cases": len(cases), "lanes": sum(len(c[2]) for c in cases), "guard_fail": 0,
              "avx_variants_bit_equal": 0, "neon_variants_bit_equal": 0,
              "neon_vs_avx2_bit_diff_lanes": 0, "neon_vs_avx2_unrelated_cases": 0, "neon_vs_avx2_unrelated_lanes": 0,
              "nan_payload_only_lanes": 0, "avx2_vs_ref_bad_lanes": 0, "neon_vs_ref_bad_lanes": 0}
        for i, (zp, s, data) in enumerate(cases):
            rows = {name: outs[name][i] for name, _ in runners}
            for name in rows:
                if rows[name][0] != "1":
                    st["guard_fail"] += 1
            av = [rows[n][1:] for n in ("avx2_gcc_O0", "avx2_gcc_O2", "avx2_clang_O0", "avx2_clang_O2")]
            ne = [rows[n][1:] for n in ("neon_zig_O0", "neon_zig_O2")]
            if all(v == av[0] for v in av):
                st["avx_variants_bit_equal"] += 1
            if ne[0] == ne[1]:
                st["neon_variants_bit_equal"] += 1
            A, N = av[0], ne[0]
            bad = 0
            for j in range(len(data)):
                ab, nb = int(A[j], 16), int(N[j], 16)
                if ab != nb:
                    st["neon_vs_avx2_bit_diff_lanes"] += 1
                    if related(ab, nb):
                        st["nan_payload_only_lanes"] += 1
                    else:
                        bad += 1
            if bad:
                st["neon_vs_avx2_unrelated_cases"] += 1
                st["neon_vs_avx2_unrelated_lanes"] += bad
                if len(cex) < 40:
                    j0 = next(j for j in range(len(data)) if not related(int(A[j], 16), int(N[j], 16)))
                    cex.append({"cat": cat, "zp": zp, "scale_bits": "%08x" % s, "batch": len(data), "lane": j0,
                                "x": data[j0] - 256 if data[j0] >= 128 else data[j0], "avx2": A[j0], "neon": N[j0]})
            if not a.no_ref:
                R = ref_out(zp, s, data)
                for j in range(len(data)):
                    if not related(int(A[j], 16), R[j]):
                        st["avx2_vs_ref_bad_lanes"] += 1
                    if not related(int(N[j], 16), R[j]):
                        st["neon_vs_ref_bad_lanes"] += 1
        result["categories"][cat] = st
        print(cat, json.dumps(st), flush=True)
    result["first_counterexamples"] = cex
    with open(os.path.join(a.out, "result.json"), "w") as f:
        json.dump(result, f, indent=1)


main()
