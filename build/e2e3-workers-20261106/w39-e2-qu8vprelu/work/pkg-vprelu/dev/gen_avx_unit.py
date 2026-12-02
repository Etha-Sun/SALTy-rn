#!/usr/bin/env python3
"""Generate the annotated AVX2 QCP unit of one qu8 prelu kernel (X-C form, unified library v1.7.0).
unit = unified x86 library header (verbatim, VEKTO_X86_BYTES_UCHAR) + context + kernel (rule-tool output, comments/includes
removed) with the kernel contract (verbatim from the bridge) and the loop invariants; only comments are added.
usage: gen_avx_unit.py <kernel> <normalized.c> <bridge.c> <out-dir>"""
import os
import re
import sys

K, NORM, BRIDGE, OUT = sys.argv[1:5]
LIB = "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.0"
KER = "xnn_qu8_%s_ukernel__avx2_u16" % K
os.makedirs(OUT, exist_ok=True)


def tokens(s):
    return re.findall(r"\w+|[^\s]", re.sub(r"/\*.*?\*/|//[^\n]*", " ", s, flags=re.S))


src = open(NORM).read()
i = src.index("void " + KER + "(")
fn = src[i:]
fn = re.sub(r"^\s*//.*\n", "", fn, flags=re.M)
br = open(BRIDGE).read()
m = re.search(r"void " + KER + r"\(.*?\)(?: XNN_OOB_READS)?\n(/\*@ With.*?\*/);", br, re.S)
contract = m.group(1)
orig = fn

at = fn.index("{")
head, body = fn[:at].rstrip(), fn[at:]
fn = head + "\n" + contract + "\n" + body

PST = ("store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *\n"
       "        store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *\n"
       "        store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *\n"
       "        store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)")
if K == "vprelu":
    CONSTS = [("vinput_zero_point", "x86_mm256_set1_epi32(zpa)"), ("vslope_zero_point", "x86_mm256_set1_epi32(zpb)"),
              ("vpositive_multiplier", "x86_mm256_set1_ps(pm)"), ("vnegative_multiplier", "x86_mm256_set1_ps(nm)")]
elif K == "vpreluc":
    CONSTS = [("vinput_zero_point", "x86_mm256_set1_epi32(zpa)"), ("vpositive_multiplier", "x86_mm256_set1_ps(pm)"),
              ("vnegative_multiplier", "x86_mm256_set1_ps(nm)"), ("vslope", "x86_mm256_set1_epi32(b0 - zpb)")]
else:
    CONSTS = [("vinput_zero_point", "x86_mm256_set1_epi32(zpa)"), ("vpositive_multiplier", "x86_mm256_set1_ps(rpm)"),
              ("vnegative_multiplier", "x86_mm256_set1_ps(nm)"), ("vslope", "x86_mm256_set1_epi32(b0 - zpb)")]
CONSTS += [("voutput_min_less_zero_point", "x86_mm256_set1_ps(Z_to_fp32(mn - zpo))"),
           ("voutput_max_less_zero_point", "x86_mm256_set1_ps(Z_to_fp32(mx - zpo))"),
           ("vmagic_bias", "x86_mm256_set1_epi32(1262485504)"),
           ("vmagic_bias_less_output_zero_point", "x86_mm256_set1_epi32(1262485504 - zpo)")]
cons = " *\n        ".join("UIntArray::full(%s.s, 8, %s)" % (v, e) for v, e in CONSTS)
if K == "vprelu":
    arrs = ("UCharArray::full(input_a@pre, batch@pre + 16, A) * UCharArray::full(input_b@pre, batch@pre + 16, B) *\n        "
            "UCharArray::full(output@pre, k, prelu_list(zpa, zpb, zpo, pm, nm, mn, mx, sublist(0, k, A), sublist(0, k, B))) *\n        ")
    ptrs = "input_a == input_a@pre + k && input_b == input_b@pre + k"
else:
    lst = "preluc_list(zpa, b0 - zpb, zpo, pm, nm, mn, mx" if K == "vpreluc" else "rpreluc_list(zpa, b0 - zpb, zpo, rpm, nm, mn, mx"
    arrs = ("UCharArray::full(input_a@pre, batch@pre + 16, A) * store(input_b, unsigned char, b0) *\n        "
            "UCharArray::full(output@pre, k, %s, sublist(0, k, A))) *\n        " % lst)
    ptrs = "slope == b0 - zpb && input_a == input_a@pre + k && input_b == input_b@pre"
INV = ("/*@ Inv exists k,\n        k == batch@pre - batch && 0 <= k && 0 <= batch && batch <= batch@pre && "
       + ptrs + " &&\n        output == output@pre + k && params == params@pre &&\n        "
       + arrs + "UCharArray::undef_full(output, batch) *\n        " + cons + " *\n        " + PST + " */")


TAIL_FACTS = "0 < batch && batch <= 7 && (" + " || ".join(
    "(batch == %d && (batch & 4) == %d && (batch & 2) == %d && (batch & 1) == %d)" % (v, v & 4, v & 2, v & 1) for v in range(1, 8)) + ")"
TAIL_ASSERT = INV.replace("/*@ Inv exists k,", "/*@ Assert exists k,", 1).replace(" 0 <= batch &&", " " + TAIL_FACTS + " &&", 1)


def once(t, pat, repl):
    n = len(re.findall(pat, t))
    if n != 1:
        sys.exit("anchor %r matched %d times" % (pat, n))
    return re.sub(pat, lambda m: repl(m), t)


fn = once(fn, r"\n([ \t]*for \(; batch >= 16 \* sizeof\(uint8_t\);)", lambda m: "\n  " + INV + "\n" + m.group(1))
fn = once(fn, r"\n([ \t]*for \(; batch >= 8 \* sizeof\(uint8_t\);)", lambda m: "\n  " + INV + "\n" + m.group(1))
fn = once(fn, r"(assert\(batch <= 7 \* sizeof\(uint8_t\)\);)", lambda m: m.group(1) + "\n    " + TAIL_ASSERT)
def load_where(m):
    arr = m.group(3)
    off = int(m.group(4) or 0)
    T = "A" if arr == "input_a" else "B"
    i = "batch@pre - batch" + (" + %d" % off if off else "")
    return "%s /*@ where b = %s@pre, i = %s, n = batch@pre + 16, T = %s */;" % (m.group(1), arr, i, T)


fn = re.sub(r"(qcpo__mm_loadu_si(?:64|128)\(&\w+, \(const __m128i\*\) \(?(input_[ab])(?: \+ (\d+))?\)?\))\s*;",
            lambda m: "%s /*@ where b = %s@pre, i = batch@pre - batch%s, n = batch@pre + 16, T = %s */;" % (
                m.group(1), m.group(2), (" + " + m.group(3)) if m.group(3) else "", "A" if m.group(2) == "input_a" else "B"), fn)
assert tokens(fn) == tokens(orig), "annotations changed C tokens"

hdr = open("%s/x86/x86_contracts.h" % LIB).read()
ctx = """
#define VEKTO_UNUSED 0
/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import PreluSpec.UCharFacts */
/*@ Extern Coq (uint8_list : list Z -> Prop)
               (Z_to_fp32 : Z -> fp32)
               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z)
               (preluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z)
               (rpreluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z) */
/*@ include strategies "mod1.strategies" */
/*@ include strategies "avx.strategies" */
typedef unsigned char uint8_t;
typedef int int32_t;
union xnn_qs8_vprelu_scalar_params {
  struct {
    int32_t input_zero_point;
    int32_t slope_zero_point;
    int32_t output_zero_point;
    float positive_multiplier;
    float rprelu_positive_multiplier;
    float negative_multiplier;
    int32_t output_min;
    int32_t output_max;
  } scalar;
};
#define NULL 0
#define INT32_C(x) x
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(c) qcp_assert(c)
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
"""
open(os.path.join(OUT, "unit.c"), "w").write(hdr + ctx + "\n" + fn + "\n")
print(os.path.join(OUT, "unit.c"))
