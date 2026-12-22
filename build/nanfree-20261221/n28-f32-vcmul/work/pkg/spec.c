/* [VEKTO-C-018] Inputs and both output arrays are pairwise disjoint.
 * There is no condition on the input values: any NaN (any payload, quiet or signaling), Inf,
 * +-0, subnormals, overflow and Inf*0 are all allowed (the former C-017b is removed).
 * Lr/Li and Rr/Ri are the actual contents of the NEON and RVV real/imaginary output buffers;
 * outputs_related is numeric equality or both NaN (C28.Observation, unchanged).
 * Planar inputs have 2*n defined floats and three readable padding floats.
 * RNE, gradual underflow, -ffp-contract=off, -fno-fast-math.
 */
int equivalent(size_t batch, const float* input_a, const float* input_b,
 float* out_neon, float* out_rvv, const struct xnn_f32_default_params* params)
/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 &&
 out_neon != 0 && out_rvv != 0 && vsl_ok(E1_RVV_MAXVL, vf) && cm_len(batch / 4, X, Y) &&
 FloatArray::full(input_a, batch / 2 + 3, X) * FloatArray::full(input_b, batch / 2 + 3, Y) *
 FloatArray::undef_full(out_neon, batch / 4) * FloatArray::undef_full(out_neon + batch / 4, batch / 4) *
 FloatArray::undef_full(out_rvv, batch / 4) * FloatArray::undef_full(out_rvv + batch / 4, batch / 4)
 Ensure exists (Lr : list fp32) (Li : list fp32) (Rr : list fp32) (Ri : list fp32),
 __return == 1 && outputs_related(batch@pre / 4, Lr, Rr) && outputs_related(batch@pre / 4, Li, Ri) &&
 FloatArray::full(input_a@pre, batch@pre / 2 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 2 + 3, Y) *
 FloatArray::full(out_neon@pre, batch@pre / 4, Lr) *
 FloatArray::full(out_neon@pre + batch@pre / 4, batch@pre / 4, Li) *
 FloatArray::full(out_rvv@pre, batch@pre / 4, Rr) *
 FloatArray::full(out_rvv@pre + batch@pre / 4, batch@pre / 4, Ri) */
{
 test_neon(batch, input_a, input_b, out_neon, params);
 test_rvv(batch, input_a, input_b, out_rvv, params) /*@ where vf = vf */;
 int real_equal = compare_outputs(out_neon, out_rvv, batch / 4);
 int imag_equal = compare_outputs(out_neon + batch / 4, out_rvv + batch / 4, batch / 4);
 return real_equal * imag_equal;
}
