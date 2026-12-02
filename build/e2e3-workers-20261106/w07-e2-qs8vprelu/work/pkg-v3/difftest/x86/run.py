#!/usr/bin/env python3
"""Differential test of every named list-level x86 function of contracts/x86/X86Lists.v (the functions the AVX2 contract
library maps each intrinsic to) against the real AVX2/SSE4.1 intrinsic (gcc -mavx2 -msse4.1, x86-64 host).
Not a proof: evidence that the Coq model matches the hardware.
usage: run.py --out <dir> --coqc <script> [--cases N]   (run under env-exec.sh; needs the compiled X86Lists.vo)
Result: <out>/x86-difftest.json with per-function case counts and failures."""
import argparse, json, os, random, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
M32 = 0xFFFFFFFF
SPECIAL_I = [0, 1, -1, 2, -2, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768, -32769, 65535, 65536,
             2147483647, -2147483648, 2147483646, -2147483647, 0x55555555, -0x55555556, 0x7f7f7f7f, -0x7f7f7f80]
SPECIAL_F = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
             0x7fc00001, 0x7f800001, 0xffc12345, 0x00000001, 0x007fffff, 0x80000001, 0x00800000, 0x7f7fffff,
             0xff7fffff, 0x4b400000, 0x4b3fffff, 0x4b400001, 0xcb400000, 0x3f000000, 0x3effffff, 0x40490fdb,
             0x4f000000, 0xcf000000, 0x5f000000, 0x33800000, 0x3e800000]
SRLI64 = [0, 1, 2, 3, 7, 8, 15, 16, 17, 24, 31, 32, 33, 40, 48, 56, 63, 64, 65]
SRLI32 = [0, 1, 7, 8, 15, 16, 17, 24, 31, 32, 33]


def s32(x):
    x &= M32
    return x - (1 << 32) if x >= (1 << 31) else x


def rnd_i(r):
    k = r.random()
    if k < 0.3:
        return r.choice(SPECIAL_I) & M32
    if k < 0.5:
        return r.randint(-300, 300) & M32
    return r.getrandbits(32)


def rnd_f(r):
    k = r.random()
    if k < 0.35:
        return r.choice(SPECIAL_F)
    if k < 0.45:  # exponent near the clamp / magic-bias range
        return (r.getrandbits(1) << 31) | (r.randint(0x96, 0x9a) << 23) | r.getrandbits(23)
    return r.getrandbits(32)


def rnd_mask(r):
    k = r.random()
    if k < 0.3:
        return r.choice([0, M32, 0x80, 0x8000, 0x800000, 0x80000000, 0x00808080, 0x7f7f7f7f, 0x80808080]) & M32
    return r.getrandbits(32)


def rnd_byte(r):
    return r.choice([r.randint(-128, 127), -128, 127, 0, -1])


def L(xs):
    return "[" + "; ".join("(%d)" % x for x in xs) + "]"


def cvt_expr(a):
    return "agen 8 (fun j => xu (x86_lane_of_f (fp32_of_Z_c (xs (Znth j %s 0)))))" % L(a)


# name -> (row generator, coq expression over the row, output kind: reg = unsigned lanes, byte16 = 16 signed bytes, val = scalar)
def spec(r):
    v8 = lambda: [rnd_i(r) for _ in range(8)]
    f8 = lambda: [rnd_f(r) for _ in range(8)]
    m8 = lambda: [rnd_mask(r) for _ in range(8)]
    w4 = lambda: [rnd_i(r) for _ in range(4)]
    bin_i = lambda: v8() + v8()
    bin_f = lambda: f8() + f8()
    S = {}
    for n in ("sub_epi32", "mullo_epi32", "cmpgt_epi32"):
        S[n] = (bin_i, (lambda n: lambda x: "x86_%s_list %s %s" % (n, L(x[:8]), L(x[8:16])))(n), "reg")
    S["cmpgt_epi32"] = (lambda: v8() + [r.choice([rnd_i(r), 0]) for _ in range(8)],
                        lambda x: "x86_cmpgt_epi32_list %s %s" % (L(x[:8]), L(x[8:16])), "reg")
    for n in ("mul_ps", "add_ps", "min_ps", "max_ps"):
        S[n] = (bin_f, (lambda n: lambda x: "x86_%s_list %s %s" % (n, L(x[:8]), L(x[8:16])))(n), "reg")
    S["blendv_epi8"] = (lambda: v8() + v8() + m8(), lambda x: "x86_blendv_epi8_list %s %s %s" % (L(x[:8]), L(x[8:16]), L(x[16:24])), "reg")
    S["blendv_ps"] = (lambda: f8() + f8() + m8(), lambda x: "x86_blendv_ps_list %s %s %s" % (L(x[:8]), L(x[8:16]), L(x[16:24])), "reg")
    S["cvtepi32_ps"] = (v8, lambda x: cvt_expr(x), "reg")
    S["cast256"] = (v8, lambda x: "x86_cast256_list %s" % L(x), "reg")
    S["castsi256_si128"] = (v8, lambda x: "x86_castsi256_si128_list %s" % L(x), "reg4")
    S["extracti128"] = (lambda: v8() + [r.randint(0, 1)], lambda x: "x86_extracti128_list %s %d" % (L(x[:8]), x[8]), "reg4")
    S["cvtepi8_epi32"] = (w4, lambda x: "x86_cvtepi8_epi32_list %s" % L(x), "reg")
    S["set1_epi32"] = (lambda: [rnd_i(r)], lambda x: "x86_set1_epi32_list (%d)" % s32(x[0]), "reg")
    S["set1_ps"] = (lambda: [rnd_f(r)], lambda x: "x86_set1_ps_list (fp32_of_bits (%d))" % x[0], "reg")
    S["setzero"] = (lambda: [], lambda x: "x86_setzero_list", "reg")
    S["packs_epi32"] = (lambda: w4() + w4(), lambda x: "x86_packs_epi32_list %s %s" % (L(x[:4]), L(x[4:8])), "reg4")
    S["packs_epi16"] = (lambda: w4() + w4(), lambda x: "x86_packs_epi16_list %s %s" % (L(x[:4]), L(x[4:8])), "reg4")
    S["srli_epi64"] = (lambda: w4() + [r.choice(SRLI64)], lambda x: "x86_srli_epi64_list %s %d" % (L(x[:4]), x[4]), "reg4")
    S["srli_epi32"] = (lambda: w4() + [r.choice(SRLI32)], lambda x: "x86_srli_epi32_list %s %d" % (L(x[:4]), x[4]), "reg4")
    S["extract_epi8"] = (lambda: w4() + [r.randint(0, 15)], lambda x: "[x86_extract_epi8_val %s %d]" % (L(x[:4]), x[4]), "val")
    S["loadu_si64"] = (lambda: [rnd_byte(r) for _ in range(8)], lambda x: "x86_loadu_si64_list %s" % L(x), "reg4")
    S["loadu_si128"] = (lambda: [rnd_byte(r) for _ in range(16)], lambda x: "x86_loadu_si128_list %s" % L(x), "reg4")
    for n in ("64", "32", "16"):
        S["storeu_si" + n] = (w4, (lambda n: lambda x: "mem16 (x86_storeu_si%s_list %s)" % (n, L(x)))(n), "byte16")
    return S


OUTLEN = {"reg": 8, "reg4": 4, "byte16": 16, "val": 1}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--cases", type=int, default=500)
    ap.add_argument("--seed", type=int, default=20261107)
    ap.add_argument("--coqc", required=True, help="script that evaluates a .v file: <script> file.v")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    r = random.Random(a.seed)
    S = spec(r)
    rows = {n: [S[n][0]() for _ in range(a.cases)] for n in S}

    stdin = []
    for n in S:
        stdin.append("%s %d" % (n, len(rows[n])))
        stdin += [" ".join(str(x) for x in row) for row in rows[n]]
    open(os.path.join(a.out, "cases.txt"), "w").write("\n".join(stdin) + "\n")
    hw = os.path.join(a.out, "hw")
    subprocess.check_call(["gcc", "-O1", "-mavx2", "-msse4.1", "-o", hw, os.path.join(HERE, "hw_list.c")])
    res = subprocess.run([hw], input="\n".join(stdin) + "\n", capture_output=True, text=True, check=True)
    got = {}
    for ln in res.stdout.strip().split("\n"):
        p = ln.split()
        got.setdefault(p[0], []).append([int(x) for x in p[1:]])

    v = ["From Coq Require Import ZArith List String.", "From SimpleC.SL Require Import SeparationLogic FloatLib.",
         "From PreluSpec Require Import PreluCore.", "From X86Contracts Require Import X86Lanes X86Lists.",
         "From FpCompute Require Import FpCompute.", "Import ListNotations.", "Local Open Scope Z_scope.",
         "Definition mem16 (l : list Z) : list Z := l ++ repeat 85 (16 - Z.to_nat (Zlength l)).", ""]
    tag = {}
    for n in S:
        tag[len(tag) + 1] = n
        v.append("Compute (%d, [%s])." % (len(tag), "; ".join(S[n][1](row) for row in rows[n])))
    open(os.path.join(a.out, "expected.v"), "w").write("\n".join(v) + "\n")
    cr = subprocess.run(["bash", a.coqc, os.path.join(a.out, "expected.v")], capture_output=True, text=True)
    open(os.path.join(a.out, "expected.out"), "w").write(cr.stdout + cr.stderr)
    if cr.returncode != 0:
        print(cr.stdout[-2000:], cr.stderr[-2000:])
        sys.exit(3)
    exp = {}
    for m in re.finditer(r'= \((\d+),\s*(.*?)\)\s*:\s*Z \*', cr.stdout, re.S):
        exp[tag[int(m.group(1))]] = [int(x) for x in re.findall(r"-?\d+", m.group(2).replace("\n", " "))]

    nan = lambda b: (b & 0x7f800000) == 0x7f800000 and (b & 0x7fffff) != 0
    summary, fails = {}, 0
    for n in S:
        e, g = exp.get(n), got.get(n, [])
        if e is None:
            summary[n] = {"error": "no Coq output"}
            fails += 1
            continue
        k = OUTLEN[S[n][2]]
        bad = 0
        if len(e) != k * a.cases or len(g) != a.cases:
            bad = a.cases
        else:
            for i in range(a.cases):
                ei, gi = e[k * i:k * i + k], g[i]
                if len(gi) != k:
                    bad += 1
                elif ei != gi:
                    if n in ("mul_ps", "add_ps") and all(x == y or (nan(x) and nan(y)) for x, y in zip(ei, gi)):
                        continue  # NaN payload of an arithmetic result is not a property of the intrinsic
                    bad += 1
        summary[n] = {"cases": a.cases, "compared_values": len(e), "failures": bad}
        fails += bad
    json.dump({"seed": a.seed, "cases": a.cases, "gcc": subprocess.check_output(["gcc", "--version"], text=True).split("\n")[0],
               "functions": summary, "total_failures": fails,
               "nan_payload_note": "mul_ps/add_ps: lanes that are NaN on both sides compare equal"},
              open(os.path.join(a.out, "x86-difftest.json"), "w"), indent=1)
    print(json.dumps(summary, indent=1))
    print("TOTAL failures:", fails)
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
