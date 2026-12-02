#!/usr/bin/env python3
"""Builds the QCP unit of the AVX2 kernel: contracts frontend + the lowered kernel (proof comments added only).
usage: mk_x86.py <lowered.normalized.c> <outdir>      writes <outdir>/kernel.c and <outdir>/frontend.h
The C tokens of the kernel are asserted unchanged (comments removed) by tokens_equal()."""
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent.parent
FN = "xnn_qs8_f32_vcvt_ukernel__avx2_u16"

STORES = "store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc)"
CONTRACT = ("/*@ With (X : list Z) (zp : Z) (sc : fp32)\n"
            "    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input != 0 && output != 0 && Zlength(X) == batch + 7 &&\n"
            "            CharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) * " + STORES + "\n"
            "    Ensure exists (L : list fp32), cvt_avx_rel(zp, sc, sublist(0, batch@pre, X), L) &&\n"
            "           CharArray::full(input@pre, batch@pre + 7, X) *\n"
            "           FloatArray::full(output@pre, batch@pre, L) * " + STORES + " */")

VZP = "UIntArray::full(vzero_point.s, 8, avx_set1_epi32_list(zp))"
VSC = "UIntArray::full(vscale.s, 8, avx_set1_list(sc))"
BODY = ("params == params@pre && batch@pre != 0 && batch@pre <= 9223372036854775807 && Zlength(X) == batch@pre + 7 &&\n"
        " 0 <= k && k <= batch@pre && batch == batch@pre - k && input == input@pre + k && output == output@pre + k * sizeof(float) &&\n"
        " cvt_pref_a(zp, sc, X, k, L) &&\n"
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
    out = out.replace("{\n  assert(batch != 0);", CONTRACT + "\n{\n  assert(batch != 0);", 1)
    for anchor in ("  for (; batch >= 16 * sizeof(int8_t)", "  for (; batch >= 8 * sizeof(int8_t)"):
        out = out.replace(anchor, "  " + INV + "\n" + anchor, 1)
    out = out.replace("    assert(batch >= 1 * sizeof(int8_t));", "    " + TAILASSERT + "\n    assert(batch >= 1 * sizeof(int8_t));", 1)
    for call, off in (("qcpo__mm_loadl_epi64(&qcpv_h1, (const __m128i*) input)", ""),
                      ("qcpo__mm_loadl_epi64(&qcpv_h2, (const __m128i*) (input + 8))", " + 8"),
                      ("qcpo__mm_loadl_epi64(&qcpv_h3, (const __m128i*) input)", ""),
                      ("qcpo__mm_loadl_epi64(&qcpv_h4, (const __m128i*) input)", "")):
        assert call in out
        out = out.replace(call, call + " /*@ where i = batch@pre - batch" + off + " */", 1)
    return func, out


def main():
    lowered = Path(sys.argv[1]).read_text()
    outdir = Path(sys.argv[2])
    outdir.mkdir(parents=True, exist_ok=True)
    func, ann = build(lowered)
    assert tokens(func) == tokens(ann.replace("\n", "\n")), "token mismatch"
    (outdir / "kernel.c").write_text('#include "frontend.h"\n' + ann)
    shutil.copy(PKG / "contracts/x86/frontend.h", outdir / "frontend.h")
    shutil.copy(PKG / "contracts/x86/vcvt_x86_arrays.strategies", outdir / "vcvt_x86_arrays.strategies")
    shutil.copy(PKG / "contracts/x86/vcvt_array_def.h", outdir / "vcvt_array_def.h")


if __name__ == "__main__":
    main()
