#!/usr/bin/env python3
"""Builds the QCP unit of the AVX2 kernel from the rule-tool output: adds only comments (contract, invariants,
where-clauses, asserts) and one #include of the contract library; the C tokens of the lowered kernel are asserted unchanged.
usage: mk_avx_unit.py <lowered.normalized.c> <outdir>   -> <outdir>/kernel.c, qcpo_avx.h, strategy files"""
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent.parent
P = "bias, am, bm, sh, ozp, omin, omax"
INC = '#include "qcpo_avx.h"'
EXT = ("/*@ Import Coq Require Import AvxKernelDefs */\n"
       "/*@ Extern Coq (av_vadd : Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z)\n"
       "               (av_pref : Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Z -> list Z -> Prop)\n"
       "               (av_out8 : Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> Z -> list Z)\n"
       "               (av_tv : list Z -> Z -> list Z)\n               (av_tv4 : list Z -> Z -> list Z) */")
NW = {"__m128i": 4, "__m256i": 8}

PARAM_STORES = " * ".join("store(&(params->scalar.%s),%s,%s)" % (f, t, v) for f, t, v in [
    ("a_zero_point", "char", "azp"), ("b_zero_point", "char", "bzp"), ("bias", "int", "bias"), ("a_multiplier", "int", "am"),
    ("b_multiplier", "int", "bm"), ("shift", "int", "sh"), ("output_zero_point", "short", "ozp"), ("output_min", "char", "omin"),
    ("output_max", "char", "omax")])
LOCALS = " * ".join("UIntArray::full(%s.s, %d, %s)" % (v, n, f) for v, n, f in [
    ("vbias", 8, "avx_set1_epi32(bias)"), ("va_multiplier", 8, "avx_set1_epi32(am)"), ("vb_multiplier", 8, "avx_set1_epi32(bm)"),
    ("vshift", 4, "avx_set1_epi64x(sh)"), ("voutput_zero_point", 8, "avx_set1_epi16(ozp)"),
    ("voutput_min", 4, "avx_set1_epi8(omin)"), ("voutput_max", 4, "avx_set1_epi8(omax)")])
RANGES = ("-128 <= azp && azp <= 127 && -128 <= bzp && bzp <= 127 && -2147483648 <= am && am <= 2147483647 && "
          "-2147483648 <= bm && bm <= 2147483647 && 0 <= sh && sh <= 31 && "
          "-32768 <= ozp && ozp <= 32767 && -128 <= omin && omin <= 127 && -128 <= omax && omax <= 127 && "
          "-2147483648 <= bias && bias <= 2147483647")
SIZES = "Zlength(A) == 8 * kk && Zlength(B) == 8 * kk && batch@pre <= 8 * kk && 8 * kk < batch@pre + 8"
INS = "CharArray::full(input_a@pre, 8 * kk, A) * CharArray::full(input_b@pre, 8 * kk, B)"

CONTRACT = ("/*@ With (A : list Z) (B : list Z) (kk : Z) (azp : Z) (bzp : Z) (am : Z) (bm : Z) (sh : Z) (ozp : Z) (omin : Z) (omax : Z) (bias : Z)\n"
            "    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input_a != 0 && input_b != 0 && output != 0 && " + SIZES.replace("@pre", "") + " && " + RANGES + " &&\n"
            "            CharArray::full(input_a, 8 * kk, A) * CharArray::full(input_b, 8 * kk, B) * CharArray::undef_full(output, batch) * " + PARAM_STORES + "\n"
            "    Ensure CharArray::full(input_a@pre, 8 * kk, A) * CharArray::full(input_b@pre, 8 * kk, B) *\n"
            "           CharArray::full(output@pre, batch@pre, av_vadd(" + P + ", sublist(0, batch@pre, A), sublist(0, batch@pre, B))) * " + PARAM_STORES + " */")


def common():
    return "params == params@pre && batch@pre > 0 && batch@pre <= 9223372036854775807 && " + SIZES + " && " + RANGES + " &&\n"


def mkbody(kind):
    # "": 16-loop head / do-while body start; "end": do-while exit
    if kind == "loop":
        kmid = " 0 <= k && k % 16 == 0 && k <= batch@pre && batch == batch@pre - k && input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k &&\n"
    elif kind == "":
        kmid = " 0 <= k && k % 8 == 0 && k <= batch@pre && batch == batch@pre - k && input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k &&\n"
    else:
        kmid = (" 0 <= k && k <= batch@pre && batch == batch@pre - k && ((k % 8 == 0 && input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k) || (batch == 0 && input_a == input_a && input_b == input_b && output == output)) &&\n")
    return (common() + kmid + " av_pref(" + P + ", A, B, k, L) &&\n " + INS + " * CharArray::full(output@pre, k, L) * CharArray::undef_full(output, batch) *\n"
            " " + PARAM_STORES + " * " + LOCALS)


BODY_LOOP = mkbody("loop")
INV = "/*@ Inv Assert exists (k : Z) (L : list Z),\n " + BODY_LOOP + " */"
INV_END = "/*@ Inv Assert exists (k : Z) (L : list Z),\n " + mkbody("end") + " */"
ASSERT = "/*@ Assert exists (k : Z) (L : list Z),\n 0 < batch && " + mkbody("") + " */"


def _case(b):
    return "(batch == %d && (batch & (4 * sizeof(int8_t))) == %d && (batch & (2 * sizeof(int8_t))) == %d && (batch & (1 * sizeof(int8_t))) == %d)" % (b, b & 4, b & 2, b & 1)


V0 = "av_out8(" + P + ", A, B, k)"


def undefs(text):
    body = text[text.index("    do {\n"):text.index("      if (!!(batch >= (8 * sizeof(int8_t)))) {")]
    decls = [(m.group(1), m.group(2)) for m in re.finditer(r"^      (__m\d+i) (\w+);$", body, flags=re.M) if m.group(2) != "vout0123456701234567"]
    return " * ".join("UIntArray::undef_full(%s.s, %d)" % (v, NW[t]) for t, v in decls)


def tail0(text):
    pre = ("/*@ Assert exists (k : Z) (L : list Z),\n 1 <= batch && batch <= 7 && (" + " || ".join(_case(b) for b in range(1, 8)) + ") &&\n " + common() +
           " 0 <= k && k % 8 == 0 && k <= batch@pre && batch == batch@pre - k && input_a == input_a@pre + k + 8 && input_b == input_b@pre + k + 8 && output == output@pre + k &&\n"
           " av_pref(" + P + ", A, B, k, L) &&\n " + INS + " * CharArray::full(output@pre, k, L) * CharArray::undef_full(output, batch) *\n " + PARAM_STORES + " * " + LOCALS +
           " * UIntArray::full(vout0123456701234567.s, 4, " + V0 + ") * " + undefs(text) + " */")
    return pre


def joint(text, c1, mask=6):
    # state after the 4-byte store (mask 4) or after the 4/2-byte partial stores (mask 6; c1: inside the 1-byte branch, last byte slot as undef_data_at)
    tv = "av_tv" if mask == 6 else "av_tv4"
    pre = ("/*@ Assert exists (k : Z) (L : list Z),\n 1 <= batch && batch <= 7 && " + ("(batch & 1) == 1 && " if c1 else "") + common() +
           " 0 <= k && k % 8 == 0 && k <= batch@pre && batch == batch@pre - k && input_a == input_a@pre + k + 8 && input_b == input_b@pre + k + 8 && output == output@pre + k + (batch & MASK) &&\n" +
           " av_pref(" + P + ", A, B, k + (batch & MASK), L) &&\n " + INS + " * CharArray::full(output@pre, k + (batch & MASK), L) * " +
           ("undef_data_at(output, char)" if c1 else "CharArray::undef_full(output, batch - (batch & MASK))") + " *\n " + PARAM_STORES + " * " + LOCALS +
           " * UIntArray::full(vout0123456701234567.s, 4, " + tv + "(" + V0 + ", batch)) * " + undefs(text) + " */")
    return pre.replace("MASK", str(mask))


def tokens(s):
    s = re.sub(r"/\*.*?\*/", " ", s, flags=re.S)
    s = re.sub(r"//[^\n]*", " ", s)
    return re.findall(r"[A-Za-z_]\w*|\d+|\S", s)


def build(text):
    out = text

    def once(a, b):
        nonlocal out
        assert out.count(a) == 1, a
        out = out.replace(a, b, 1)
    once("/* Subset of src/xnnpack/common.h", INC + "\n" + EXT + "\n/* Subset of src/xnnpack/common.h")
    once("restrict params)\n{\n", "restrict params)\n" + CONTRACT + "\n{\n")
    a = "  for (; batch >= 16 * sizeof(int8_t);"
    once(a, "  " + INV + "\n" + a)
    a = "    do {\n"
    once(a, a + "      " + ASSERT + "\n")
    once("    } while (batch != 0);", "    } " + INV_END + "\n    while (batch != 0);")
    a = "      } else {\n        if (batch & (4 * sizeof(int8_t))) {"
    once(a, "      } else {\n        " + tail0(text) + "\n        if (batch & (4 * sizeof(int8_t))) {")
    a = "        if (batch & (2 * sizeof(int8_t))) {\n"
    once(a, "        " + joint(text, False, 4) + "\n" + a)
    a = "        if (batch & (1 * sizeof(int8_t))) {\n"
    once(a, "        " + joint(text, False) + "\n" + a + "          " + joint(text, True) + "\n")
    lines = out.split("\n")
    seen = {"input_a": 0, "input_b": 0}
    tail = next(i for i, l in enumerate(lines) if "if (!!(batch != 0)) {" in l)
    for i, l in enumerate(lines):
        m = re.match(r"(\s*qcpo__mm_loadl_epi64\(&\w+, \(const __m128i\*\) \(?(input_[ab])( \+ 8)?\)?\))(;)$", l)
        if m:
            arr = m.group(2)
            off = 8 if m.group(3) else 0
            lst = "A" if arr == "input_a" else "B"
            lines[i] = "%s /*@ where b = %s@pre, n = 8 * kk, i = batch@pre - batch + %d, T = %s */%s" % (m.group(1), arr, off, lst, m.group(4))
    n = sum(1 for l in lines if "where b =" in l)
    assert n == 6, n
    return "\n".join(lines)


def main():
    lowered = Path(sys.argv[1]).read_text()
    outdir = Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    ann = build(lowered)
    assert tokens(ann.replace(INC, "")) == tokens(lowered), "token mismatch"
    (outdir / "kernel.c").write_text(ann)
    for f in ("qcpo_avx.h", "vadd_avx_arrays.strategies", "vadd_array_def.h"):
        shutil.copy(PKG / "contracts/avx" / f, outdir / f)


if __name__ == "__main__":
    main()
