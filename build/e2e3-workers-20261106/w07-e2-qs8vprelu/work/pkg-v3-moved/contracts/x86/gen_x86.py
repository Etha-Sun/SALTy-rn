#!/usr/bin/env python3
"""Generates the C part of the x86 intrinsic contract library (out-parameter form of the rule tool's X-C output):
   x86_types.h   register types (struct with one `unsigned int s[N]` array field)
   x86_extern.h  Coq import + Extern list (function types)
   x86_decls.h   one contract per qcpo_* operation, qcp_copy___m128i, qcp_assert (no function bodies)
usage: gen_x86.py <outdir>
Every contract is functional: the result register (array field) = a named list function of X86Lists.v applied to the
operand lists; operands are returned unchanged; no False, no existential post-condition."""
import os
import sys

out = sys.argv[1]
W = {"__m256": 8, "__m256i": 8, "__m128i": 4}
decls = []


def U(v, n, L):
    return "UIntArray::full(%s->s, %d, %s)" % (v, n, L)


def op(name, ret, ptys, nres, pure, fn):
    """ptys: list of (kind, type): 'v' = vector operand (const T *), 's' = scalar by value."""
    params = ["%s *qcp_r" % ret] if ret else []
    req, ens, wv = [], [], []
    for i, (k, t) in enumerate(ptys):
        n = "a%d" % i
        if k == "v":
            params.append("const %s *%s" % (t, n))
            wv.append("(X%d : list Z)" % i)
            req.append(U(n, W[t], "X%d" % i))
            ens.append(U(n + "@pre", W[t], "X%d" % i))
        else:
            params.append("%s %s" % (t, n))
    req.append("UIntArray::undef_full(qcp_r->s, %d)" % nres)
    ens.append(U("qcp_r@pre", nres, fn))
    pre = " && ".join(pure) + " && " if pure else ""
    decls.append("void %s(%s)\n/*@ %sRequire %s%s\n    Ensure %s */;" % (
        name, ", ".join(params), ("With " + " ".join(wv) + "\n    ") if wv else "", pre, " * ".join(req), " * ".join(ens)))


for nm, ty, fn in [("sub_epi32", "__m256i", "x86_sub_epi32_list"), ("mullo_epi32", "__m256i", "x86_mullo_epi32_list"),
                   ("cmpgt_epi32", "__m256i", "x86_cmpgt_epi32_list"), ("mul_ps", "__m256", "x86_mul_ps_list"),
                   ("add_ps", "__m256", "x86_add_ps_list"), ("min_ps", "__m256", "x86_min_ps_list"), ("max_ps", "__m256", "x86_max_ps_list")]:
    op("qcpo__mm256_" + nm, ty, [("v", ty)] * 2, 8, [], "%s(X0, X1)" % fn)
op("qcpo__mm256_blendv_epi8", "__m256i", [("v", "__m256i")] * 3, 8, [], "x86_blendv_epi8_list(X0, X1, X2)")
op("qcpo__mm256_blendv_ps", "__m256", [("v", "__m256")] * 3, 8, [], "x86_blendv_ps_list(X0, X1, X2)")
op("qcpo__mm256_cvtepi32_ps", "__m256", [("v", "__m256i")], 8, [], "x86_cvtepi32_ps_list(X0)")
op("qcpo__mm256_castsi256_ps", "__m256", [("v", "__m256i")], 8, [], "x86_cast256_list(X0)")
op("qcpo__mm256_castps_si256", "__m256i", [("v", "__m256")], 8, [], "x86_cast256_list(X0)")
op("qcpo__mm256_setzero_si256", "__m256i", [], 8, [], "x86_setzero_list")
op("qcpo__mm256_set1_epi32", "__m256i", [("s", "int")], 8, [], "x86_set1_epi32_list(a0@pre)")
op("qcpo__mm256_set1_ps", "__m256", [("s", "float")], 8, [], "x86_set1_ps_list(a0@pre)")
op("qcpo__mm256_castsi256_si128", "__m128i", [("v", "__m256i")], 4, [], "x86_castsi256_si128_list(X0)")
op("qcpo__mm256_extracti128_si256", "__m128i", [("v", "__m256i"), ("s", "int")], 4, ["0 <= a1", "a1 <= 1"], "x86_extracti128_list(X0, a1@pre)")
op("qcpo__mm256_cvtepi8_epi32", "__m256i", [("v", "__m128i")], 8, [], "x86_cvtepi8_epi32_list(X0)")
op("qcpo__mm_packs_epi32", "__m128i", [("v", "__m128i")] * 2, 4, [], "x86_packs_epi32_list(X0, X1)")
op("qcpo__mm_packs_epi16", "__m128i", [("v", "__m128i")] * 2, 4, [], "x86_packs_epi16_list(X0, X1)")
op("qcpo__mm_srli_epi64", "__m128i", [("v", "__m128i"), ("s", "int")], 4, [], "x86_srli_epi64_list(X0, a1@pre)")
op("qcpo__mm_srli_epi32", "__m128i", [("v", "__m128i"), ("s", "int")], 4, [], "x86_srli_epi32_list(X0, a1@pre)")

for nm, nbytes in (("si64", 8), ("si128", 16)):
    decls.append("""void qcpo__mm_loadu_%s(__m128i *qcp_r, const void *a0)
/*@ With (A : list Z)
    Require Zlength(A) == %d && CharArray::full(a0, %d, A) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure CharArray::full(a0@pre, %d, A) * UIntArray::full(qcp_r@pre->s, 4, x86_loadu_%s_list(A)) */;""" % (nm, nbytes, nbytes, nbytes, nm))
for nm, nbytes in (("si64", 8), ("si32", 4), ("si16", 2)):
    decls.append("""void qcpo__mm_storeu_%s(void *a0, const __m128i *a1)
/*@ With (W : list Z) (V : list Z)
    Require Zlength(W) == %d && CharArray::full(a0, %d, W) * UIntArray::full(a1->s, 4, V)
    Ensure CharArray::full(a0@pre, %d, x86_storeu_%s_list(V)) * UIntArray::full(a1@pre->s, 4, V) */;""" % (nm, nbytes, nbytes, nbytes, nm))
decls.append("""int qcpo__mm_extract_epi8(const __m128i *a0, int a1)
/*@ With (V : list Z)
    Require 0 <= a1 && a1 < 16 && UIntArray::full(a0->s, 4, V)
    Ensure __return == x86_extract_epi8_val(V, a1@pre) && UIntArray::full(a0@pre->s, 4, V) */;""")
decls.append("""void qcp_copy___m128i(__m128i *dst, const __m128i *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;""")
decls.append("""void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;""")

L1 = "list Z -> list Z"
L2 = "list Z -> list Z -> list Z"
L3 = "list Z -> list Z -> list Z -> list Z"
fn_ty = {}
for f in ("cvtepi32_ps", "cast256", "castsi256_si128", "cvtepi8_epi32", "loadu_si64", "loadu_si128", "storeu_si64", "storeu_si32", "storeu_si16"):
    fn_ty["x86_%s_list" % f] = L1
for f in ("sub_epi32", "mullo_epi32", "cmpgt_epi32", "mul_ps", "add_ps", "min_ps", "max_ps", "packs_epi32", "packs_epi16"):
    fn_ty["x86_%s_list" % f] = L2
for f in ("blendv_epi8", "blendv_ps"):
    fn_ty["x86_%s_list" % f] = L3
fn_ty.update({"x86_set1_epi32_list": "Z -> list Z", "x86_set1_ps_list": "fp32 -> list Z", "x86_setzero_list": "list Z",
              "x86_extracti128_list": "list Z -> Z -> list Z", "x86_srli_epi64_list": "list Z -> Z -> list Z",
              "x86_srli_epi32_list": "list Z -> Z -> list Z", "x86_extract_epi8_val": "list Z -> Z -> Z"})

types = """#ifndef VEKTO_X86_TYPES_H
#define VEKTO_X86_TYPES_H
typedef struct __m256 { unsigned int s[8]; } __m256;
typedef struct __m256i { unsigned int s[8]; } __m256i;
typedef struct __m128i { unsigned int s[4]; } __m128i;
#endif
"""
extern = ("/*@ Import Coq Require Import X86Contracts.X86Lists */\n"
          "/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)\n"
          "               (UIntArray::full : Z -> Z -> list Z -> Assertion)\n"
          "               (UIntArray::undef_full : Z -> Z -> Assertion)\n" +
          "\n".join("               (%s : %s)" % (k, v) for k, v in sorted(fn_ty.items())) + " */\n")
os.makedirs(out, exist_ok=True)
open(os.path.join(out, "x86_types.h"), "w").write(types)
open(os.path.join(out, "x86_extern.h"), "w").write(extern)
open(os.path.join(out, "x86_decls.h"), "w").write("\n".join(decls) + "\n")
