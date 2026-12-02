#!/usr/bin/env python3
"""Generates the x86 (SSE/AVX2) intrinsic contract library qcpo_avx.h in the rule tool's X-C out-parameter form.
A vector is a struct with one `unsigned int s[N]` field (N = 8 for __m256i, 4 for __m128i), 32-bit little-endian words.
Every contract is functional: the written vector (or the bytes written to memory, or the returned scalar) equals one named Coq
function of contracts/avx/AvxLists.v applied to the input vector lists; the named functions are differentially tested against
the real instructions (contracts/difftest).  usage: gen_qcpo_avx.py > qcpo_avx.h"""

N = {"__m128i": 4, "__m256i": 8}
FUNS = {  # Coq name -> QCP type
    "avx_set1_epi32": "Z -> list Z", "avx_set1_epi16": "Z -> list Z", "avx_set1_epi8": "Z -> list Z", "avx_set1_epi64x": "Z -> list Z",
    "avx_loadl_epi64": "list Z -> list Z", "avx_cvtepi8_epi32": "list Z -> list Z", "avx_mullo_epi32": "list Z -> list Z -> list Z",
    "avx_add_epi32": "list Z -> list Z -> list Z", "avx_sra_epi32": "list Z -> list Z -> list Z",
    "avx_packs_epi32_256": "list Z -> list Z -> list Z", "avx_packs_epi32_128": "list Z -> list Z -> list Z",
    "avx_adds_epi16_256": "list Z -> list Z -> list Z", "avx_adds_epi16_128": "list Z -> list Z -> list Z",
    "avx_packs_epi16_128": "list Z -> list Z -> list Z", "avx_cast256_128": "list Z -> list Z", "avx_extracti128_hi": "list Z -> list Z",
    "avx_shuffle_epi32": "list Z -> Z -> list Z", "avx_max_epi8": "list Z -> list Z -> list Z", "avx_min_epi8": "list Z -> list Z -> list Z",
    "avx_srli_epi64": "list Z -> Z -> list Z", "avx_srli_epi32": "list Z -> Z -> list Z", "avx_storeu_si128": "list Z -> list Z",
    "avx_storel_epi64": "list Z -> list Z", "avx_storeu_si32": "list Z -> list Z", "avx_storeu_si16": "list Z -> list Z",
    "avx_extract_epi8": "list Z -> Z -> Z"}

out = []
used = set()


def U(p, ty):
    return "UIntArray::undef_full(%s->s, %d)" % (p, N[ty])


def F(p, ty, v):
    return "UIntArray::full(%s->s, %d, %s)" % (p, N[ty], v)


def D(sig, with_, req, ens):
    out.append("%s\n/*@ %sRequire %s\n    Ensure %s */;" % (sig, ("With %s\n    " % with_) if with_ else "", req, ens))


def use(*fs):
    used.update(fs)


def scalar_set1(fn, ty, cty, coq):
    use(coq)
    D("void qcpo_%s(%s *qcp_r, %s a0)" % (fn, ty, cty), "", "emp * %s" % U("qcp_r", ty), F("qcp_r@pre", ty, "%s(a0@pre)" % coq))


def unary(fn, tout, tin, coq):
    use(coq)
    D("void qcpo_%s(%s *qcp_r, const %s *a0)" % (fn, tout, tin), "(X : list Z)",
      "%s * %s" % (U("qcp_r", tout), F("a0", tin, "X")), "%s * %s" % (F("a0@pre", tin, "X"), F("qcp_r@pre", tout, "%s(X)" % coq)))


def binary(fn, tout, ta, tb, coq):
    use(coq)
    D("void qcpo_%s(%s *qcp_r, const %s *a0, const %s *a1)" % (fn, tout, ta, tb), "(X : list Z) (Y : list Z)",
      "%s * %s * %s" % (U("qcp_r", tout), F("a0", ta, "X"), F("a1", tb, "Y")),
      "%s * %s * %s" % (F("a0@pre", ta, "X"), F("a1@pre", tb, "Y"), F("qcp_r@pre", tout, "%s(X, Y)" % coq)))


def imm_op(fn, tout, tin, coq, req=""):
    use(coq)
    D("void qcpo_%s(%s *qcp_r, const %s *a0, int a1)" % (fn, tout, tin), "(X : list Z)",
      "%s%s * %s" % (req, U("qcp_r", tout), F("a0", tin, "X")),
      "%s * %s" % (F("a0@pre", tin, "X"), F("qcp_r@pre", tout, "%s(X, a1@pre)" % coq)))


scalar_set1("_mm256_set1_epi32", "__m256i", "int", "avx_set1_epi32")
scalar_set1("_mm256_set1_epi16", "__m256i", "short", "avx_set1_epi16")
scalar_set1("_mm_set1_epi64x", "__m128i", "long long", "avx_set1_epi64x")
scalar_set1("_mm_set1_epi8", "__m128i", "char", "avx_set1_epi8")

use("avx_loadl_epi64")
D("void qcpo__mm_loadl_epi64(__m128i *qcp_r, const __m128i_u * a0)", "(b : Z) (n : Z) (i : Z) (T : list Z)",
  "0 <= i && i + 8 <= n && a0 == b + i && %s * CharArray::full(b, n, T)" % U("qcp_r", "__m128i"),
  "CharArray::full(b, n, T) * %s" % F("qcp_r@pre", "__m128i", "avx_loadl_epi64(sublist(i, i + 8, T))"))

unary("_mm256_cvtepi8_epi32", "__m256i", "__m128i", "avx_cvtepi8_epi32")
binary("_mm256_mullo_epi32", "__m256i", "__m256i", "__m256i", "avx_mullo_epi32")
binary("_mm256_add_epi32", "__m256i", "__m256i", "__m256i", "avx_add_epi32")
binary("_mm256_sra_epi32", "__m256i", "__m256i", "__m128i", "avx_sra_epi32")
binary("_mm256_packs_epi32", "__m256i", "__m256i", "__m256i", "avx_packs_epi32_256")
binary("_mm256_adds_epi16", "__m256i", "__m256i", "__m256i", "avx_adds_epi16_256")
unary("_mm256_castsi256_si128", "__m128i", "__m256i", "avx_cast256_128")
imm_op("_mm256_extracti128_si256", "__m128i", "__m256i", "avx_extracti128_hi", "a1 == 1 && ")
out[-1] = out[-1].replace("avx_extracti128_hi(X, a1@pre)", "avx_extracti128_hi(X)")
use("avx_extracti128_hi")
used.discard("avx_extracti128_hi")
used.add("avx_extracti128_hi")
binary("_mm_packs_epi16", "__m128i", "__m128i", "__m128i", "avx_packs_epi16_128")
binary("_mm_packs_epi32", "__m128i", "__m128i", "__m128i", "avx_packs_epi32_128")
binary("_mm_adds_epi16", "__m128i", "__m128i", "__m128i", "avx_adds_epi16_128")
imm_op("_mm_shuffle_epi32", "__m128i", "__m128i", "avx_shuffle_epi32")
binary("_mm_max_epi8", "__m128i", "__m128i", "__m128i", "avx_max_epi8")
binary("_mm_min_epi8", "__m128i", "__m128i", "__m128i", "avx_min_epi8")
imm_op("_mm_srli_epi64", "__m128i", "__m128i", "avx_srli_epi64")
imm_op("_mm_srli_epi32", "__m128i", "__m128i", "avx_srli_epi32")


def store(fn, ptype, nbytes, coq):
    use(coq)
    D("void qcpo_%s(%s a0, const __m128i *a1)" % (fn, ptype), "(p : Z) (m : Z) (V : list Z)",
      "a0 == p && %d <= m && CharArray::undef_full(p, m) * %s" % (nbytes, F("a1", "__m128i", "V")),
      "CharArray::full(p, %d, %s(V)) * CharArray::undef_full(p + %d, m - %d) * %s" % (nbytes, coq, nbytes, nbytes, F("a1@pre", "__m128i", "V")))


store("_mm_storel_epi64", "__m128i_u *", 8, "avx_storel_epi64")
store("_mm_storeu_si128", "__m128i_u *", 16, "avx_storeu_si128")
store("_mm_storeu_si16", "void *", 2, "avx_storeu_si16")
store("_mm_storeu_si32", "void *", 4, "avx_storeu_si32")

use("avx_extract_epi8")
D("int qcpo__mm_extract_epi8(const __m128i *a0, int a1)", "(V : list Z)",
  "0 <= a1 && a1 < 16 && %s" % F("a0", "__m128i", "V"),
  "__return == avx_extract_epi8(V, a1@pre) && %s" % F("a0@pre", "__m128i", "V"))

for ty in ("__m128i", "__m256i"):
    D("void qcp_copy_%s(%s *dst, const %s *src)" % (ty, ty, ty), "(V : list Z)",
      "%s * %s" % (U("dst", ty), F("src", ty, "V")), "%s * %s" % (F("src@pre", ty, "V"), F("dst@pre", ty, "V")))

hdr = ["/* GENERATED by contracts/avx/gen_qcpo_avx.py -- do not edit. x86 SSE/AVX2 intrinsic contract library (functional, out-parameter form). */",
       "/*@ Import Coq Require Import AvxLists */",
       "/*@ Import Coq Require Import AvxModel */",
       "/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)\n"
       "               (CharArray::undef_full : Z -> Z -> Assertion)\n"
       "               (UIntArray::full : Z -> Z -> list Z -> Assertion)\n"
       "               (UIntArray::undef_full : Z -> Z -> Assertion)\n"
       "               (Znth : {A} -> Z -> list A -> A -> A)\n"
       "               (sublist : {A} -> Z -> Z -> list A -> list A)\n"
       "               (app : {A} -> list A -> list A -> list A)\n"
       "               (Zlength : {A} -> list A -> Z)\n"
       "               (UndefStructPred__m128i : Z -> Assertion)\n"
       "               (UndefStructPred__m256i : Z -> Assertion) */",
       '/*@ include strategies "vadd_avx_arrays.strategies" */',
       "/*@ Extern Coq " + "\n               ".join("(%s : %s)" % (f, FUNS[f]) for f in sorted(used)) + " */"]
assert used <= set(FUNS), used - set(FUNS)
print("\n".join(hdr))
print("\n".join(out))
