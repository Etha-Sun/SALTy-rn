#!/usr/bin/env python3
"""Single-relaxation counterexamples: records that satisfy all init-image conditions except one.
Runs the real binaries (avx2_O2 host, neon_O2 under qemu-aarch64) in detail mode on the 65536-pair group
and reports the first differing (a, b) pair. Writes difftest/cex.json."""
import json, os, struct, subprocess, sys
W = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, W)
import run as R

def wrap32(x): return (x + 2**31) % 2**32 - 2**31

def init_bias(azp, bzp, am, bm, s):
    return wrap32(2**(s - 1) - am * azp - bm * bzp) if 1 <= s <= 31 else 0

def rec(azp, bzp, bias, am, bm, shift, ozp, mn, mx):
    return struct.pack("<bbxx", azp, bzp) + struct.pack("<iiii", bias, am, bm, shift) + struct.pack("<hbb", ozp, mn, mx)

def first_diff(r):
    outs = R.first_diff(r.hex(), 0)
    return outs

import random
RNG = random.Random(20261107)
CASES = []
def add(label, relaxed, azp, bzp, am, bm, s, ozp=0, mn=-128, mx=127, bias=None):
    b = init_bias(azp, bzp, am, bm, s) if bias is None else bias
    CASES.append((label, relaxed, dict(a_zero_point=azp, b_zero_point=bzp, bias=b, a_multiplier=am, b_multiplier=bm,
                                       shift=s, output_zero_point=ozp, output_min=mn, output_max=mx)))

def search(label, relaxed, gen, tries=60):
    """first random record from gen() on which the binaries differ; else the last one (recorded as no counterexample)"""
    last = None
    for _ in range(tries):
        f = gen(); last = f
        r = rec(f["a_zero_point"], f["b_zero_point"], f["bias"], f["a_multiplier"], f["b_multiplier"], f["shift"],
                f["output_zero_point"], f["output_min"], f["output_max"])
        d = first_diff(r)
        if d is not None:
            return dict(label=label, relaxed=relaxed, params=f, first_diff=d, tries=_ + 1)
    return dict(label=label, relaxed=relaxed, params=last, first_diff=None, tries=tries)

def g(shift_rng, mult_rng, bias_mode):
    def gen():
        azp, bzp = RNG.randint(-128, 127), RNG.randint(-128, 127)
        am, bm = RNG.randint(*mult_rng) * RNG.choice([-1, 1]), RNG.randint(*mult_rng) * RNG.choice([-1, 1])
        sh = RNG.randint(*shift_rng)
        b = init_bias(azp, bzp, am, bm, sh)
        if bias_mode == "no_round": b = wrap32(-am * azp - bm * bzp)
        elif bias_mode == "zero": b = 0
        return dict(a_zero_point=azp, b_zero_point=bzp, bias=b, a_multiplier=am, b_multiplier=bm, shift=sh,
                    output_zero_point=RNG.randint(-300, 300), output_min=-128, output_max=127)
    return gen

SEARCHES = [
 ("control: all init conditions hold", "-", g((12, 30), (0, 2**21), "init")),
 ("shift in 1..11 only relaxed (|mult| <= 2^21)", "shift<12", g((1, 11), (0, 2**21), "init")),
 ("shift = 31 only relaxed (|mult| <= 2^21)", "shift>30", g((31, 31), (0, 2**21), "init")),
 ("|multiplier| in (2^21, 2^31) only relaxed", "|mult|>2^21", g((12, 30), (2**21 + 1, 2**31 - 1), "init")),
 ("bias without the rounding term 2^(shift-1) only relaxed", "bias", g((12, 30), (0, 2**21), "no_round")),
 ("bias = 0 only relaxed", "bias", g((12, 30), (0, 2**21), "zero")),
 ("shift = 0 (bias formula undefined, bias=0)", "shift=0", g((0, 0), (0, 2**21), "zero")),
]

def main():
    res = []
    for label, relaxed, gen in SEARCHES:
        r = search(label, relaxed, gen)
        res.append(r)
        print(label, "->", r["first_diff"], "tries", r["tries"], flush=True)
    json.dump(res, open(os.path.join(W, "cex.json"), "w"), indent=1)

if __name__ == "__main__":
    main()
