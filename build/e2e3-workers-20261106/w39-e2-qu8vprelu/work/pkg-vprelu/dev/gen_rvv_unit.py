#!/usr/bin/env python3
"""Generate the annotated RVV QCP unit of one qu8 prelu kernel for one VLEN.
unit = unified library header (rvv_contracts_vlen<V>.h, verbatim) + context + kernel (rule-tool output) with
the kernel contract (verbatim from the bridge) and the loop invariant / `where` annotations; only comments are added.
usage: gen_rvv_unit.py <kernel> <vlen> <lowered.c> <bridge.c> <out-dir>"""
import os
import re
import sys

K, V, LOW, BRIDGE, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
LIB = "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.7.0"
N = V // 8
KER = "xnn_qu8_%s_ukernel__rvv_u1v" % K
os.makedirs(OUT, exist_ok=True)

def tokens(s):
    return re.findall(r"\w+|[^\s]", re.sub(r"/\*.*?\*/|//[^\n]*", " ", s, flags=re.S))

low = open(LOW).read()
i = low.index("void " + KER + "(")
fn = low[i:]
br = open(BRIDGE).read().replace("@N@", str(N))
m = re.search(r"void " + KER + r"\(.*?\)\n(/\*@ With.*?\*/);", br, re.S)
contract = m.group(1)

PSTORES = ("store(&(params->scalar.input_zero_point), int, zpa) * store(&(params->scalar.slope_zero_point), int, zpb) *\n"
           "        store(&(params->scalar.output_zero_point), int, zpo) * store(&(params->scalar.positive_multiplier), float, pm) *\n"
           "        store(&(params->scalar.rprelu_positive_multiplier), float, rpm) * store(&(params->scalar.negative_multiplier), float, nm) *\n"
           "        store(&(params->scalar.output_min), int, mn) * store(&(params->scalar.output_max), int, mx)")
COMMON = ("k == batch@pre - batch && 1 <= k && k <= batch@pre && output == output@pre + k && params == params@pre &&\n"
          "        input_zero_point == zpa &&\n"
          "        bits32(output_min_less_zero_point) == bits32(Z_to_fp32(mn - zpo)) && bits32(output_max_less_zero_point) == bits32(Z_to_fp32(mx - zpo)) &&\n"
          "        bits32(magic_bias) == 1262485504 && magic_bias_less_output_zero_point == 1262485504 - zpo &&\n")
if K == "vprelu":
    pre = "slope_zero_point == zpb && bits32(positive_multiplier) == bits32(pm) && bits32(negative_multiplier) == bits32(nm) && input_a == input_a@pre + k && input_b == input_b@pre + k &&\n        "
    mem = ("UCharArray::full(input_a@pre, batch@pre, A) * UCharArray::full(input_b@pre, batch@pre, B) *\n"
           "        UCharArray::full(output@pre, k, prelu_list(zpa, zpb, zpo, pm, nm, mn, mx, sublist(0, k, A), sublist(0, k, B))) *\n"
           "        UCharArray::undef_full(output, batch) *\n        ")
elif K == "vpreluc":
    pre = "slope == b0 - zpb && bits32(positive_multiplier) == bits32(pm) && bits32(negative_multiplier) == bits32(nm) && input_a == input_a@pre + k && input_b == input_b@pre &&\n        "
    mem = ("UCharArray::full(input_a@pre, batch@pre, A) * store(input_b, unsigned char, b0) *\n"
           "        UCharArray::full(output@pre, k, preluc_list(zpa, b0 - zpb, zpo, pm, nm, mn, mx, sublist(0, k, A))) *\n"
           "        UCharArray::undef_full(output, batch) *\n        ")
else:
    pre = "slope == b0 - zpb && bits32(positive_multiplier) == bits32(rpm) && bits32(negative_multiplier) == bits32(nm) && input_a == input_a@pre + k && input_b == input_b@pre &&\n        "
    mem = ("UCharArray::full(input_a@pre, batch@pre, A) * store(input_b, unsigned char, b0) *\n"
           "        UCharArray::full(output@pre, k, rpreluc_list(zpa, b0 - zpb, zpo, rpm, nm, mn, mx, sublist(0, k, A))) *\n"
           "        UCharArray::undef_full(output, batch) *\n        ")
inv = "/*@ Inv exists k,\n        " + COMMON + "        " + pre + "vsl_ok(%d, vf) &&\n        " % N + mem + PSTORES + " */"

# contract after the signature
at = fn.index("{")
body_head, body = fn[:at].rstrip(), fn[at:]
fn2 = body_head + "\n" + contract + "\n" + body
# loop invariant between the closing brace of the do body and `while`
anchor = "  } while (batch != 0);"
assert fn2.count(anchor) == 1
fn2 = fn2.replace(anchor, "  }\n  " + inv + "\n  while (batch != 0);")
# where-annotations
fn2 = fn2.replace("__riscv_vsetvl_e8m1(batch);", "__riscv_vsetvl_e8m1(batch) /*@ where vf = vf */;")
fn2 = fn2.replace("qcp_p_vle8_v_u8m1(&va_u8v, input_a, n);", "qcp_p_vle8_v_u8m1(&va_u8v, input_a, n) /*@ where b = input_a@pre, n = batch@pre, L = A */;")
fn2 = fn2.replace("qcp_p_vle8_v_u8m1(&vb_u8v, input_b, n);", "qcp_p_vle8_v_u8m1(&vb_u8v, input_b, n) /*@ where b = input_b@pre, n = batch@pre, L = B */;")
assert tokens(fn2) == tokens(fn), "annotations changed C tokens"

hdr = open("%s/rvv/rvv_contracts_vlen%d.h" % (LIB, V)).read()
arr = {"vuint8m1_t": "UCharArray", "vbool8_t": "UCharArray", "vint32m4_t": "UIntArray", "vuint32m4_t": "UIntArray",
       "vfloat32m4_t": "UIntArray", "vint16m2_t": "UShortArray", "vuint16m2_t": "UShortArray"}
model = ("From Coq Require Import ZArith String List.\nFrom SimpleC.SL Require Export Mem SeparationLogic.\n"
         "Import Snaive_C_Rules64.\nLocal Open Scope string_scope.\nLocal Open Scope sac.\n")
for t, a in arr.items():
    model += 'Definition UndefStructPred%s (p : Z) : Assertion := %s.undef_full &(p # "%s" ->ₛ "s") %d.\n' % (t, a, t, N)
ctx = """
/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import PreluRvv%d.Model */
/*@ Import Coq Require Import PreluSpec.UCharFacts */
/*@ Extern Coq (uint8_list : list Z -> Prop)
               (Z_to_fp32 : Z -> fp32)
               (fp32_of_bits : Z -> fp32)
               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z)
               (preluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z)
               (rpreluc_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z) */
/*@ include strategies "mod1.strategies" */
/*@ include strategies "rvv.strategies" */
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
#define INT64_MAX 9223372036854775807
#define __RISCV_VXRM_RNU 0
#define assert(c) qcp_assert(c)
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
""" % V
open(os.path.join(OUT, "unit.c"), "w").write(hdr + ctx + "\n" + fn2 + "\n")
open(os.path.join(OUT, "Model.v"), "w").write(model)
print(os.path.join(OUT, "unit.c"))
