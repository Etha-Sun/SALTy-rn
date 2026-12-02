/* [VEKTO-C-018] Inputs and both output arrays are pairwise disjoint.
 * [VEKTO-C-017b] Inputs, products and final sums/differences contain no NaN.
 * Planar inputs have 2*n defined floats and three readable padding floats.
 * RNE, gradual underflow, -ffp-contract=off, -fno-fast-math.
 */
int equivalent(size_t batch, const float* input_a, const float* input_b,
 float* out_neon, float* out_rvv, const struct xnn_f32_default_params* params)
/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 &&
 out_neon != 0 && out_rvv != 0 && vsl_ok(E1_RVV_MAXVL, vf) && cm_ok(batch / 4, X, Y) &&
 FloatArray::full(input_a, batch / 2 + 3, X) * FloatArray::full(input_b, batch / 2 + 3, Y) *
 FloatArray::undef_full(out_neon, batch / 4) * FloatArray::undef_full(out_neon + batch / 4, batch / 4) *
 FloatArray::undef_full(out_rvv, batch / 4) * FloatArray::undef_full(out_rvv + batch / 4, batch / 4)
 Ensure __return == 1 &&
 FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(out_neon@pre, batch@pre / 4, cm_piece(0, 0, batch@pre / 4, batch@pre / 4, X, Y)) *
 FloatArray::full(out_neon@pre + batch@pre / 4, batch@pre / 4, cm_piece(1, 0, batch@pre / 4, batch@pre / 4, X, Y)) *
 FloatArray::full(out_rvv@pre, batch@pre / 4, cm_piece(0, 0, batch@pre / 4, batch@pre / 4, X, Y)) *
 FloatArray::full(out_rvv@pre + batch@pre / 4, batch@pre / 4, cm_piece(1, 0, batch@pre / 4, batch@pre / 4, X, Y)) */
{
 test_neon(batch, input_a, input_b, out_neon, params);
 test_rvv(batch, input_a, input_b, out_rvv, params) /*@ where vf = vf */;
 int real_equal = compare_outputs(out_neon, out_rvv, batch / 4);
 int imag_equal = compare_outputs(out_neon + batch / 4, out_rvv + batch / 4, batch / 4);
 return real_equal * imag_equal;
}
