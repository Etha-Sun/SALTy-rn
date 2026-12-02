#!/usr/bin/env python3
"""Differential test of every named RVV lane function in contracts/rvv/RvvLanes.v against the real instruction
(qemu-riscv64 at VLEN 128/256/512; qemu 7.2 and 11.1.3).  Not a proof: evidence that the Coq model matches the
hardware semantics.  usage: run.py --out <dir> --coqc <script> [--cases N]   (run under env-exec.sh; needs RvvLanes.vo)
Result: <out>/rvv-difftest.json."""
import argparse, json, os, random, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
T = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools"
ZIG = T + "/ziglang/zig"
QEMUS = {"qemu-7.2": T + "/qemu-riscv64-static", "qemu-11.1.3": T + "/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64"}
SPECIAL_I = [0, 1, -1, 2, -2, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768, -32769, 65535, 65536,
             2147483647, -2147483648, 2147483646, -2147483647, 0x55555555, -0x55555556, 16777216, 16777217, 33554433]
SPECIAL_F = [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000,
             0x7fc00001, 0x7f800001, 0xffc12345, 0x00000001, 0x007fffff, 0x80000001, 0x00800000, 0x7f7fffff,
             0xff7fffff, 0x4b400000, 0x4b3fffff, 0x4b400001, 0xcb400000, 0x3f000000, 0x3effffff, 0x40490fdb,
             0x4f000000, 0xcf000000, 0x5f000000, 0x33800000, 0x3e800000]


def s32(x):
    x &= 0xFFFFFFFF
    return x - (1 << 32) if x >= (1 << 31) else x


def ri(r):
    k = r.random()
    if k < 0.3:
        return r.choice(SPECIAL_I)
    if k < 0.5:
        return r.randint(-300, 300)
    return s32(r.getrandbits(32))


def rf(r):
    k = r.random()
    if k < 0.35:
        return s32(r.choice(SPECIAL_F))
    if k < 0.45:
        return s32((r.getrandbits(1) << 31) | (r.randint(0x96, 0x9a) << 23) | r.getrandbits(23))
    return s32(r.getrandbits(32))


def r8(r):
    return r.choice([r.randint(-128, 127), -128, 127, 0, -1])


def r16(r):
    return r.choice([r.randint(-32768, 32767), -32768, 32767, 0, -1, 127, 128, -128, -129])


# fn -> (generator for one lane (a, b, m), scalar generator, expected-expression builder, kind)
def gens(r, L):
    avls = [1, 2, L - 1, L, L + 1, L + L // 2, 2 * L - 1, 2 * L, 2 * L + 1, 3 * L, 1000, 65535, 1 << 20, (1 << 31) - 1]
    return {
        "vsetvl": (lambda: (0, 0, 0), lambda: r.choice(avls + [r.randint(1, 4 * L)]), None),
        "vsext": (lambda: (r8(r), 0, 0), lambda: 0, lambda a, b, m, x: "lane_vsext %s" % a),
        "vsub": (lambda: (ri(r), 0, 0), lambda: ri(r), lambda a, b, m, x: "lane_vsub %s %s" % (a, x)),
        "vmul": (lambda: (ri(r), ri(r), 0), lambda: 0, lambda a, b, m, x: "lane_vmul %s %s" % (a, b)),
        "vmslt": (lambda: (ri(r), 0, 0), lambda: r.choice([0, ri(r)]), lambda a, b, m, x: "lane_vmslt %s %s" % (a, x)),
        "vmerge": (lambda: (ri(r), ri(r), r.randint(0, 1)), lambda: 0, lambda a, b, m, x: "lane_vmerge %s %s %s" % (m, a, b)),
        "vfmv": (lambda: (0, 0, 0), lambda: rf(r), lambda a, b, m, x: "lane_vfmv (fb %s)" % x),
        "vfmerge": (lambda: (rf(r), 0, r.randint(0, 1)), lambda: rf(r), lambda a, b, m, x: "lane_vfmerge %s %s (fb %s)" % (m, a, x)),
        "vfcvt": (lambda: (ri(r), 0, 0), lambda: 0, lambda a, b, m, x: "lane_of_f (fp32_of_Z_c %s)" % a),
        "vfmul": (lambda: (rf(r), rf(r), 0), lambda: 0, lambda a, b, m, x: "lane_vfmul %s %s" % (a, b)),
        "vfmax": (lambda: (rf(r), 0, 0), lambda: rf(r), lambda a, b, m, x: "lane_vfmax %s (fb %s)" % (a, x)),
        "vfmin": (lambda: (rf(r), 0, 0), lambda: rf(r), lambda a, b, m, x: "lane_vfmin %s (fb %s)" % (a, x)),
        "vfadd": (lambda: (rf(r), 0, 0), lambda: rf(r), lambda a, b, m, x: "lane_vfadd %s (fb %s)" % (a, x)),
        "vnclip16": (lambda: (ri(r), 0, 0), lambda: 0, lambda a, b, m, x: "lane_vnclip16 %s" % a),
        "vnclip8": (lambda: (r16(r), 0, 0), lambda: 0, lambda a, b, m, x: "lane_vnclip8 %s" % a),
        "vle8": (lambda: (r8(r), 0, 0), lambda: 0, None),
        "vse8": (lambda: (r8(r), r8(r), 0), lambda: 0, None),
    }


NAN_OK = ("vfmul", "vfadd", "vfmax", "vfmin")


def isnan(b):
    b &= 0xFFFFFFFF
    return (b & 0x7f800000) == 0x7f800000 and (b & 0x7fffff) != 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--cases", type=int, default=24)
    ap.add_argument("--seed", type=int, default=20261107)
    ap.add_argument("--coqc", required=True)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    hw = os.path.join(a.out, "hw-rv")
    subprocess.check_call([ZIG, "cc", "-target", "riscv64-linux-musl", "-mcpu=baseline_rv64+v", "-O1", "-static",
                           "-o", hw, os.path.join(HERE, "hw.c")])
    summary, fails = {}, 0
    vs_cases = set()
    for V in (128, 256, 512):
        L = V // 8
        r = random.Random(a.seed + V)
        G = gens(r, L)
        stdin, exp_items, order, avl_of = [], [], [], {}
        for fn, (gl, gs, ex) in G.items():
            for vl in (L, r.randint(1, L), 1, L - 1 if L > 1 else 1):
                rows = []
                for _ in range(a.cases):
                    lanes = [gl() for _ in range(L)]
                    rows.append(([t[0] for t in lanes], [t[1] for t in lanes], [t[2] for t in lanes], gs()))
                stdin.append("%s %d %d" % (fn, vl, len(rows)))
                for A, B, M, x in rows:
                    stdin.append(" ".join(map(str, A + B + M + [x])))
                order.append((fn, vl, len(rows)))
                for A, B, M, x in rows:
                    z = lambda v: "(%d)" % v
                    if fn == "vsetvl":
                        avl_of[len(exp_items)] = x
                        e = "[0]"
                    elif fn == "vle8":
                        e = "[" + "; ".join(z(A[j]) for j in range(vl)) + "]"
                    elif fn == "vse8":
                        e = "vse8_res %d %d [%s] [%s]" % (vl, L, "; ".join(z(v) for v in A), "; ".join(z(v) for v in B))
                    else:
                        e = "[" + "; ".join(ex(z(A[j]), z(B[j]), z(M[j]), z(x)) for j in range(vl)) + "]"
                    exp_items.append(e)
        inp = os.path.join(a.out, "cases-v%d.txt" % V)
        open(inp, "w").write("\n".join(stdin) + "\n")
        coq = ["From Coq Require Import ZArith List.", "From SimpleC.SL Require Import SeparationLogic FloatLib.",
               "From PreluSpec Require Import PreluCore.", "From RvvContracts Require Import RvvLanes.", "From FpCompute Require Import FpCompute.",
               "Import ListNotations.", "Local Open Scope Z_scope.",
               "Definition fb (z : Z) : fp32 := fp32_of_bits (z mod 4294967296).", ""]
        for i, e in enumerate(exp_items):
            coq.append("Compute (%d, %s)." % (i + 1, e))
        cv = os.path.join(a.out, "expected_v%d.v" % V)
        open(cv, "w").write("\n".join(coq) + "\n")
        cr = subprocess.run(["bash", a.coqc, cv], capture_output=True, text=True)
        open(os.path.join(a.out, "expected_v%d.out" % V), "w").write(cr.stdout + cr.stderr)
        if cr.returncode != 0:
            print(cr.stdout[-2000:], cr.stderr[-2000:])
            sys.exit(3)
        exp = {}
        for m in re.finditer(r"= \((\d+),\s*(.*?)\)\s*:\s*Z \*", cr.stdout, re.S):
            exp[int(m.group(1))] = [int(x) for x in re.findall(r"-?\d+", m.group(2).replace("\n", " "))]
        assert len(exp) == len(exp_items), (len(exp), len(exp_items))
        for qn, q in QEMUS.items():
            cpu = "rv64,v=true,vlen=%d,vext_spec=v1.0" % V
            res = subprocess.run([q, "-cpu", cpu, hw], input="\n".join(stdin) + "\n", capture_output=True, text=True)
            if res.returncode != 0:
                print("qemu failure", qn, V, res.returncode, res.stderr[-500:])
                sys.exit(4)
            lines = res.stdout.strip().split("\n")
            assert len(lines) == len(exp_items), (len(lines), len(exp_items))
            i = 0
            for fn, vl, nc in order:
                key = "%s@vlen%d@%s" % (fn, V, qn)
                s = summary.setdefault(key, {"cases": 0, "lanes_compared": 0, "failures": 0})
                for _ in range(nc):
                    got = [int(t) for t in lines[i].split()[1:]]
                    want = exp[i + 1]
                    if fn == "vsetvl":
                        vs_cases.add((V, avl_of[i], got[0]))
                        s["cases"] += 1
                        s["lanes_compared"] += 1
                        i += 1
                        continue
                    i += 1
                    s["cases"] += 1
                    s["lanes_compared"] += len(want)
                    if len(got) != len(want):
                        s["failures"] += 1
                        continue
                    for g, w in zip(got, want):
                        if g == w:
                            continue
                        if fn in NAN_OK and isnan(g) and isnan(w):
                            continue
                        s["failures"] += 1
                        fails += 1
    # vsetvl: the contract is the relation vsetvl_rel (RVV 1.0 three sections); every hardware (VLEN, avl, vl) must satisfy it
    vs = ["From Coq Require Import ZArith Lia.", "From RvvContracts Require Import RvvLanes.", "Local Open Scope Z_scope.", ""]
    for k, (V, avl, vl) in enumerate(sorted(vs_cases)):
        vs.append("Lemma vs_%d : vsetvl_rel %d %d %d. Proof. unfold vsetvl_rel; lia. Qed." % (k, V // 8, avl, vl))
    vf = os.path.join(a.out, "vsetvl_cases.v")
    open(vf, "w").write("\n".join(vs) + "\n")
    cr = subprocess.run(["bash", a.coqc, vf], capture_output=True, text=True)
    open(os.path.join(a.out, "vsetvl_cases.out"), "w").write(cr.stdout + cr.stderr)
    if cr.returncode != 0:
        fails += 1
        summary.setdefault("vsetvl@coq@relation", {"cases": 0, "lanes_compared": 0, "failures": 0})["failures"] += 1
    # aggregate per function over the two qemus
    agg = {}
    for key, s in summary.items():
        fn, v, q = key.split("@")
        d = agg.setdefault(fn, {"cases": 0, "lanes_compared": 0, "failures": 0})
        for k in d:
            d[k] += s[k]
    json.dump({"seed": a.seed, "vlens": [128, 256, 512], "qemus": list(QEMUS), "per_function": agg, "detail": summary,
               "total_failures": fails,
               "nan_note": "vfmul/vfadd/vfmax/vfmin: results that are NaN on both sides compare equal (payload of an arithmetic NaN "
                           "is not part of the contract); vfmv/vfmerge/vfcvt are compared bit-exactly"},
              open(os.path.join(a.out, "rvv-difftest.json"), "w"), indent=1)
    print(json.dumps(agg, indent=1))
    print("TOTAL failures:", fails)
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
