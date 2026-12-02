#!/usr/bin/env python3
"""Differential test of the original vclamp kernels: NEON u64 (qemu-aarch64) vs AVX2 u128 (host), s8 and u8.

Checks per case: (1) NEON output == model A, AVX2 output == model B (position-dependent min/max order, see MODELS),
(2) no write below the output, no read past input+batch+15 (guard pages), (3) counts of A==B / A!=B.
Writes difftest/result.json.  Usage: python3 difftest/run.py [--out difftest/result.json]
"""
import json, os, random, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.environ.get("VEKTO_REPO", "/srv/home/yuechunsun/tools/lean")
XNN = REPO + "/benchmark/XNNPACK"
TOOLS = os.environ.get("VEKTO_TOOLS", REPO + "/research/sol-pipeline-comparison-20261030/tools")
STUB = os.path.join(ROOT, "tools-vendor", "rvv_ptr_lower", "stub-include")
ZIG = TOOLS + "/ziglang/zig"
QEMU = TOOLS + "/qemu-aarch64-static"
BUILD = os.environ.get("VEKTO_DT_BUILD", os.path.join(ROOT, "difftest", "build"))


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def build(signed):
    os.makedirs(BUILD, exist_ok=True)
    tag = "s8" if signed else "u8"
    incs = ["-I", XNN, "-I", XNN + "/include", "-I", ROOT, "-I", STUB]
    src = os.path.join(ROOT, "difftest", "kernel_dt.c")
    neon = os.path.join(BUILD, f"dt_{tag}_neon")
    avx2 = os.path.join(BUILD, f"dt_{tag}_avx2")
    sh([ZIG, "cc", "-target", "aarch64-linux-musl", "-O2", "-static", f"-DSIGNED={int(signed)}", "-DKERN_NEON", *incs, src, "-o", neon])
    sh(["gcc", "-O2", "-mavx2", f"-DSIGNED={int(signed)}", "-DKERN_AVX2", *incs, src, "-o", avx2])
    return neon, avx2


def run(cmd, cases):
    text = "".join(f"{b} {lo} {hi} {s}\n" for (b, lo, hi, s) in cases)
    p = subprocess.run(cmd, input=text, capture_output=True, text=True, check=True)
    rows = []
    for line in p.stdout.splitlines():
        b, lo, hi, ok, out, inp = line.split(" ")
        rows.append((int(b), int(lo), int(hi), int(ok), bytes.fromhex(out), bytes.fromhex(inp)))
    assert len(rows) == len(cases), (len(rows), len(cases))
    return rows


def model(signed, x, lo, hi, order):
    if order == "MM":
        return min(max(x, lo), hi)
    return max(min(x, hi), lo)


def a_model(signed, inp, b, lo, hi):
    cut = 64 * (b // 64)
    return bytes(((model(signed, tosig(signed, inp[i]), lo, hi, "MM" if i < cut else "mM")) & 255) for i in range(b))


def b_model(signed, inp, b, lo, hi):
    cut = 128 * (b // 128) if signed else b
    return bytes(((model(signed, tosig(signed, inp[i]), lo, hi, "MM" if i < cut else "mM")) & 255) for i in range(b))


def tosig(signed, v):
    return v - 256 if signed and v >= 128 else v


def cases_for(signed):
    rnd = random.Random(20261107 + int(signed))
    rng = (-128, 127) if signed else (0, 255)
    specials = ([-128, -127, -64, -1, 0, 1, 63, 126, 127] if signed else [0, 1, 2, 127, 128, 129, 200, 254, 255])
    pairs_all = [(a, b) for a in specials for b in specials]
    cases = []
    seed = 1
    big = [383, 384, 385, 511, 512, 513, 640, 1000, 4096, 4097]
    for b in list(range(1, 301)) + big:
        if b in big or b in (1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 191, 192, 255, 256, 257):
            pairs = pairs_all
        else:
            pairs = []
            for k in range(30):
                a, c = rnd.randint(*rng), rnd.randint(*rng)
                if k % 3 == 0 and a < c:
                    a, c = c, a
                pairs.append((a, c))
        for (lo, hi) in pairs:
            cases.append((b, lo, hi, seed))
            seed += 1
    return cases


def main():
    out_path = os.path.join(ROOT, "difftest", "result.json")
    if "--out" in sys.argv:
        out_path = sys.argv[sys.argv.index("--out") + 1]
    result = {}
    ok_all = True
    for signed in (True, False):
        tag = "s8" if signed else "u8"
        neon, avx2 = build(signed)
        cases = cases_for(signed)
        rn = run([QEMU, neon], cases)
        ra = run([avx2], cases)
        stats = dict(cases=len(cases), neon_model_mismatch=0, avx2_model_mismatch=0, guard_fail=0,
                     a_eq_b=0, a_ne_b=0, a_ne_b_with_lo_le_hi=0, a_eq_b_with_lo_gt_hi=0, ne_examples=[],
                     ref_mismatch_lo_le_hi=0)
        for c, n, a in zip(cases, rn, ra):
            b, lo, hi = c[0], c[1], c[2]
            assert n[:3] == a[:3] == (b, lo, hi) and n[5] == a[5]
            inp = n[5]
            if not (n[3] and a[3]):
                stats["guard_fail"] += 1
            if n[4] != a_model(signed, inp, b, lo, hi):
                stats["neon_model_mismatch"] += 1
            if a[4] != b_model(signed, inp, b, lo, hi):
                stats["avx2_model_mismatch"] += 1
            if lo <= hi:
                ref = bytes((min(max(tosig(signed, inp[i]), lo), hi) & 255) for i in range(b))
                if n[4] != ref or a[4] != ref:
                    stats["ref_mismatch_lo_le_hi"] += 1
            if n[4] == a[4]:
                stats["a_eq_b"] += 1
                if lo > hi:
                    stats["a_eq_b_with_lo_gt_hi"] += 1
            else:
                stats["a_ne_b"] += 1
                if lo <= hi:
                    stats["a_ne_b_with_lo_le_hi"] += 1
                if len(stats["ne_examples"]) < 3 and b <= 70:
                    stats["ne_examples"].append(dict(batch=b, lo=lo, hi=hi, neon=n[4].hex(), avx2=a[4].hex(), input=inp[:b].hex()))
        # smallest counterexample: print first A!=B
        result[tag] = stats
        bad = stats["neon_model_mismatch"] + stats["avx2_model_mismatch"] + stats["guard_fail"] + stats["ref_mismatch_lo_le_hi"] + stats["a_ne_b_with_lo_le_hi"]
        if bad:
            ok_all = False
        print(tag, {k: v for k, v in stats.items() if k != "ne_examples"})
    result["ok"] = ok_all
    with open(out_path, "w") as f:
        json.dump(result, f, indent=1)
    print("ok" if ok_all else "FAIL", out_path)
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
