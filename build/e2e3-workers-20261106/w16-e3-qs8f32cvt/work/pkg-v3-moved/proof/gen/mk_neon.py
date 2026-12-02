#!/usr/bin/env python3
"""Builds the QCP unit of the NEON kernel: contracts frontend + the lowered kernel (proof comments added only).
usage: mk_neon.py <lowered.normalized.c> <outdir>      writes <outdir>/kernel.c, frontend.h and the strategy files
The C tokens of the kernel are asserted unchanged (comments removed) by tokens_equal()."""
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent.parent
FN = "xnn_qs8_f32_vcvt_ukernel__neon_u32"

STORES = "store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc)"
RANGE = "-128 <= zp && zp <= 127"
CONTRACT = ("/*@ With (X : list Z) (zp : Z) (sc : fp32)\n"
            "    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input != 0 && output != 0 && Zlength(X) == batch + 7 && " + RANGE + " &&\n"
            "            CharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) * " + STORES + "\n"
            "    Ensure exists (L : list fp32), cvt_neon_rel(zp, sc, sublist(0, batch@pre, X), L) &&\n"
            "           CharArray::full(input@pre, batch@pre + 7, X) *\n"
            "           FloatArray::full(output@pre, batch@pre, L) * " + STORES + " */")

VZP = " * ".join("store(&(vminus_zero_point.s%d),short,-zp)" % i for i in range(8))
VSC = " * ".join("store(&(vscale.s%d),float,sc)" % i for i in range(4))
BODY = ("params == params@pre && batch@pre != 0 && batch@pre <= 9223372036854775807 && Zlength(X) == batch@pre + 7 && " + RANGE + " &&\n"
        " 0 <= k && k <= batch@pre && batch == batch@pre - k && input == input@pre + k && output == output@pre + k * sizeof(float) &&\n"
        " cvt_pref_n(zp, sc, X, k, L) &&\n"
        " CharArray::full(input@pre, batch@pre + 7, X) * FloatArray::full(output@pre, k, L) * FloatArray::undef_full(output, batch) *\n"
        " " + STORES + " * " + VZP + " * " + VSC)
INV = "/*@ Inv Assert exists (k : Z) (L : list fp32),\n " + BODY + " */"


def _case(b):
    return "(batch == %d && (batch & (4 * sizeof(int8_t))) == %d && (batch & (2 * sizeof(int8_t))) == %d && (batch & (1 * sizeof(int8_t))) == %d)" % (b, b & 4, b & 2, b & 1)


BITS = " || ".join(_case(b) for b in range(1, 8))
TAILASSERT = "/*@ Assert exists (k : Z) (L : list fp32),\n 1 <= batch && batch <= 7 && (" + BITS + ") &&\n " + BODY + " */"


def tokens(s):
    s = re.sub(r"/\*.*?\*/", " ", s, flags=re.S)
    s = re.sub(r"//[^\n]*", " ", s)
    return re.findall(r"[A-Za-z_]\w*|\d+|\S", s)


def build(lowered_text):
    a = lowered_text.index("void " + FN)
    func = lowered_text[a:]
    out = func
    assert "{\n  assert(batch != 0);" in out
    out = out.replace("{\n  assert(batch != 0);", CONTRACT + "\n{\n  assert(batch != 0);", 1)
    for anchor in ("  for (; batch >= 32 * sizeof(int8_t)", "  for (; batch >= 8 * sizeof(int8_t)"):
        assert anchor in out
        out = out.replace(anchor, "  " + INV + "\n" + anchor, 1)
    anchor = "    assert(batch >= 1 * sizeof(int8_t));"
    assert anchor in out
    out = out.replace(anchor, "    " + TAILASSERT + "\n" + anchor, 1)
    offs = ["", " + 8", " + 16", " + 24", "", ""]
    parts = out.split("vld1_s8(input)")
    assert len(parts) == len(offs) + 1, len(parts)
    res = parts[0]
    for off, rest in zip(offs, parts[1:]):
        res += "vld1_s8(input) /*@ where i = batch@pre - batch" + off + " */" + rest
    return func, res


def main():
    lowered = Path(sys.argv[1]).read_text()
    outdir = Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    func, ann = build(lowered)
    assert tokens(func) == tokens(ann), "token mismatch"
    (outdir / "kernel.c").write_text('#include "frontend.h"\n' + ann)
    for f in ("frontend.h", "vcvt_neon_arrays.strategies", "vcvt_array_def.h"):
        shutil.copy(PKG / "contracts/neon" / f, outdir / f)


if __name__ == "__main__":
    main()
