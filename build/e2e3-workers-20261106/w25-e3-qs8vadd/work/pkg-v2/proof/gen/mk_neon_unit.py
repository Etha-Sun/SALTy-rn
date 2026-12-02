#!/usr/bin/env python3
"""Builds the QCP unit of the NEON kernel from the rule-tool output: adds only comments (contract, invariants,
where-clauses) and one #include of the contract library; the C tokens of the lowered kernel are asserted unchanged.
usage: mk_neon_unit.py <lowered.normalized.c> <outdir>   -> <outdir>/kernel.c, qcpo_neon.h, strategy files"""
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent.parent
FN = "xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32"
P = "azp, bzp, am, bm, sh, ozp, omin, omax"
INC = '#include "qcpo_neon.h"'


def lanes(var, ty, val, n):
    return " * ".join("store(&(%s.s%d),%s,%s)" % (var, i, ty, val) for i in range(n))


PARAM_STORES = " * ".join("store(&(params->scalar.%s),%s,%s)" % (f, t, v) for f, t, v in [
    ("a_zero_point", "char", "azp"), ("b_zero_point", "char", "bzp"), ("bias", "int", "bias"), ("a_multiplier", "int", "am"),
    ("b_multiplier", "int", "bm"), ("shift", "int", "sh"), ("output_zero_point", "short", "ozp"), ("output_min", "char", "omin"),
    ("output_max", "char", "omax")])
LOCALS = " * ".join([lanes("va_zero_point", "char", "azp", 8), lanes("vb_zero_point", "char", "bzp", 8),
                     lanes("va_multiplier", "int", "am", 4), lanes("vb_multiplier", "int", "bm", 4),
                     lanes("vright_shift", "int", "-sh", 4), lanes("voutput_zero_point", "short", "ozp", 8),
                     lanes("voutput_min", "char", "omin", 16), lanes("voutput_max", "char", "omax", 16)])
RANGES = ("-128 <= azp && azp <= 127 && -128 <= bzp && bzp <= 127 && -2147483648 <= am && am <= 2147483647 && "
          "-2147483648 <= bm && bm <= 2147483647 && -2147483647 <= sh && sh <= 2147483647 && "
          "-32768 <= ozp && ozp <= 32767 && -128 <= omin && omin <= 127 && -128 <= omax && omax <= 127 && "
          "-2147483648 <= bias && bias <= 2147483647")
SIZES = "Zlength(A) == 8 * kk && Zlength(B) == 8 * kk && batch@pre <= 8 * kk && 8 * kk < batch@pre + 8"

CONTRACT = ("/*@ With (A : list Z) (B : list Z) (kk : Z) (azp : Z) (bzp : Z) (am : Z) (bm : Z) (sh : Z) (ozp : Z) (omin : Z) (omax : Z) (bias : Z)\n"
            "    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input_a != 0 && input_b != 0 && output != 0 && " + SIZES.replace("@pre", "") + " && " + RANGES + " &&\n"
            "            CharArray::full(input_a, 8 * kk, A) * CharArray::full(input_b, 8 * kk, B) * CharArray::undef_full(output, batch) * " + PARAM_STORES + "\n"
            "    Ensure CharArray::full(input_a@pre, 8 * kk, A) * CharArray::full(input_b@pre, 8 * kk, B) *\n"
            "           CharArray::full(output@pre, batch@pre, nl_vadd(" + P + ", sublist(0, batch@pre, A), sublist(0, batch@pre, B))) * " + PARAM_STORES + " */")

def mkbody(kind):
    # kind: "" loop head / pre-load; "ld" after the tail loads (pointers advanced by 8); "end" do-while exit (else-branch exit has batch == 0, k == batch@pre)
    if kind == "end":
        # the last 1-byte tail store does not advance output, hence output + k % 2 in the exit disjunct
        kmid = " 0 <= k && k <= batch@pre && batch == batch@pre - k && ((k % 8 == 0 && input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k) || (batch == 0 && input_a == input_a && input_b == input_b && output + k % 2 == output@pre + k)) &&\n"
    else:
        off = " + 8" if kind == "ld" else ""
        kmid = " 0 <= k && k % 8 == 0 && k <= batch@pre && batch == batch@pre - k && input_a == input_a@pre + k" + off + " && input_b == input_b@pre + k" + off + " && output == output@pre + k &&\n"
    return ("params == params@pre && batch@pre > 0 && batch@pre <= 9223372036854775807 && " + SIZES + " && " + RANGES + " &&\n" + kmid +
            " nl_pref(" + P + ", A, B, k, L) &&\n"
            " CharArray::full(input_a@pre, 8 * kk, A) * CharArray::full(input_b@pre, 8 * kk, B) * CharArray::full(output@pre, k, L) * CharArray::undef_full(output, batch) *\n"
            " " + PARAM_STORES + " * " + LOCALS)


BODY = mkbody("")
INV = "/*@ Inv Assert exists (k : Z) (L : list Z),\n " + BODY + " */"
INV_END = "/*@ Inv Assert exists (k : Z) (L : list Z),\n " + mkbody("end") + " */"
ASSERT = "/*@ Assert exists (k : Z) (L : list Z),\n 0 < batch && " + BODY + " */"


def _case(b):
    return "(batch == %d && (batch & (4 * sizeof(int8_t))) == %d && (batch & (2 * sizeof(int8_t))) == %d && (batch & (1 * sizeof(int8_t))) == %d)" % (b, b & 4, b & 2, b & 1)


VOUT = " * ".join("store(&(vout01234567.s%d),char,nlane(%s, Znth(k + %d, A, 0), Znth(k + %d, B, 0)))" % (i, P, i, i) for i in range(8))
FIELDS = {"int8x8_t": 8, "int16x8_t": 8, "int16x4_t": 4, "int32x4_t": 4}


def tail_assert(text):
    # loop-body vector locals other than vout are kept as owned-but-undefined (a weakening), so that scope exit can drop them
    body = text[text.index("    do {\n"):text.index("      if (!!(batch >= (8 * sizeof(int8_t)))) {")]
    decls = [(m.group(1), m.group(2)) for m in re.finditer(r"^      (int\d+x\d+_t) (\w+);$", body, flags=re.M) if m.group(2) != "vout01234567"]
    undef = " * ".join("undef_data_at(&(%s.s%d))" % (v, i) for t, v in decls for i in range(FIELDS[t]))
    return ("/*@ Assert exists (k : Z) (L : list Z),\n 1 <= batch && batch <= 7 && (" + " || ".join(_case(b) for b in range(1, 8)) + ") &&\n " + mkbody("ld") + " * " + VOUT + " * " + undef + " */")


def tokens(s):
    s = re.sub(r"/\*.*?\*/", " ", s, flags=re.S)
    s = re.sub(r"//[^\n]*", " ", s)
    return re.findall(r"[A-Za-z_]\w*|\d+|\S", s)


def build(text):
    out = text
    anchor = "void qcp_assert("
    assert out.count(anchor) == 1
    out = out.replace(anchor, INC + "\n" + anchor, 1)
    a = "restrict params)\n{\n"
    assert out.count(a) == 1
    out = out.replace(a, "restrict params)\n" + CONTRACT + "\n{\n", 1)
    a = "  for (; batch >= 32 * sizeof(int8_t);"
    assert out.count(a) == 1
    out = out.replace(a, "  " + INV + "\n" + a, 1)
    a = "    do {\n"
    assert out.count(a) == 1
    out = out.replace(a, a + "      " + ASSERT + "\n", 1)
    a = "    } while (batch != 0);"
    assert out.count(a) == 1
    out = out.replace(a, "    } " + INV_END + "\n    while (batch != 0);", 1)
    a = "      } else {\n        if (batch & (4 * sizeof(int8_t))) {"
    assert out.count(a) == 1
    out = out.replace(a, "      } else {\n        " + tail_assert(text) + "\n        if (batch & (4 * sizeof(int8_t))) {", 1)
    lines = out.split("\n")
    seen = {"input_a": 0, "input_b": 0}
    tail = next(i for i, l in enumerate(lines) if "if (!!(batch != 0)) {" in l)
    for i, l in enumerate(lines):
        m = re.match(r"(\s*qcpo_vld1_s8\(&\w+, (input_[ab])\))(; input_[ab] \+= 8;)$", l)
        if m:
            arr = m.group(2)
            off = 0
            if i < tail:
                off = 8 * seen[arr]
                seen[arr] += 1
            lst = "A" if arr == "input_a" else "B"
            lines[i] = "%s /*@ where b = %s@pre, n = 8 * kk, i = batch@pre - batch + %d, T = %s */%s" % (m.group(1), arr, off, lst, m.group(3))
    n = sum(1 for l in lines if "where b =" in l)
    assert n == 10, n
    return "\n".join(lines)


def main():
    lowered = Path(sys.argv[1]).read_text()
    outdir = Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    ann = build(lowered)
    assert tokens(ann.replace(INC, "")) == tokens(lowered), "token mismatch"
    (outdir / "kernel.c").write_text(ann)
    for f in ("qcpo_neon.h", "vadd_neon_arrays.strategies", "vadd_array_def.h"):
        shutil.copy(PKG / "contracts/neon" / f, outdir / f)


if __name__ == "__main__":
    main()
