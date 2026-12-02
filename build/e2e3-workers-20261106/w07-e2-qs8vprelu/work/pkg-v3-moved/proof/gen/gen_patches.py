#!/usr/bin/env python3
"""Generates proof/annotations/patches.json: the proof annotations (comments only) of the AVX2 unit.
usage: gen_patches.py <out.json>"""
import json
import sys

FN = "xnn_qs8_vprelu_ukernel__avx2_u16"
PARAMS_FIELDS = [("input_zero_point", "int", "zpa"), ("slope_zero_point", "int", "zpb"), ("output_zero_point", "int", "zpo"),
                 ("positive_multiplier", "float", "pm"), ("rprelu_positive_multiplier", "float", "rpm"),
                 ("negative_multiplier", "float", "nm"), ("output_min", "int", "mn"), ("output_max", "int", "mx")]


def params(p):
    return " * ".join("store(&(%s->scalar.%s), %s, %s)" % (p, f, t, v) for f, t, v in PARAMS_FIELDS)


def lanes(name, val, n=8):
    return " * ".join("store(&(%s.s%d), int, %s)" % (name, i, val) for i in range(n))


CONSTS = [("vinput_zero_point", "zpa"), ("vslope_zero_point", "zpb"),
          ("vpositive_multiplier", "x86_set1_ps(pm)"), ("vnegative_multiplier", "x86_set1_ps(nm)"),
          ("voutput_min_less_zero_point", "x86_set1_ps(Z_to_fp32(mn - zpo))"),
          ("voutput_max_less_zero_point", "x86_set1_ps(Z_to_fp32(mx - zpo))"),
          ("vmagic_bias", "x86_set1_ps(fp32_of_bits(1262485504))"),
          ("vmagic_bias_less_output_zero_point", "1262485504 - zpo")]

RANGE = ("-2147483648 <= mn - zpo && mn - zpo <= 2147483647 && "
         "-2147483648 <= mx - zpo && mx - zpo <= 2147483647 && "
         "-2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647")

SPEC = """/*@ With (zpa : Z) (zpb : Z) (zpo : Z) (pm : fp32) (nm : fp32) (rpm : fp32) (mn : Z) (mx : Z)
         (A : list Z) (B : list Z) (W : list Z)
    Require 0 < batch && batch <= INT64_MAX && input_a != 0 && input_b != 0 && output != 0 &&
            Zlength(A) == batch + 16 && Zlength(B) == batch + 16 && Zlength(W) == batch &&
            %(range)s &&
            CharArray::full(input_a, batch + 16, A) * CharArray::full(input_b, batch + 16, B) * CharArray::full(output, batch, W) *
            %(params)s
    Ensure CharArray::full(input_a@pre, batch@pre + 16, A) * CharArray::full(input_b@pre, batch@pre + 16, B) *
           CharArray::full(output@pre, batch@pre, prelu_list(zpa, zpb, zpo, pm, nm, mn, mx, sublist(0, batch@pre, A), sublist(0, batch@pre, B))) *
           %(params_post)s */""" % dict(range=RANGE, params=params("params"), params_post=params("params@pre"))

INV = """/*@ Inv exists k,
        k == batch@pre - batch && 0 <= k && k <= batch@pre &&
        input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k && params == params@pre &&
        %(consts)s *
        CharArray::full(input_a@pre, batch@pre + 16, A) * CharArray::full(input_b@pre, batch@pre + 16, B) *
        CharArray::full(output@pre, batch@pre, app(prelu_list(zpa, zpb, zpo, pm, nm, mn, mx, sublist(0, k, A), sublist(0, k, B)), sublist(k, batch@pre, W))) *
        %(params)s */""" % dict(consts=" * ".join(lanes(n, v) for n, v in CONSTS), params=params("params"))

patches = [
    dict(func=FN, anchor="@BODY", pos="before", text=SPEC),
    dict(func=FN, anchor="for (; batch >= 16 * sizeof(int8_t); batch -= 16 * sizeof(int8_t))", pos="before", text=INV),
    dict(func=FN, anchor="for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t))", pos="before", text=INV),
]
json.dump(patches, open(sys.argv[1], "w"), indent=1)
