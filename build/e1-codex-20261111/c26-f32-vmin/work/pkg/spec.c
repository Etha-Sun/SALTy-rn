/* [VEKTO-C-017] Conditional result: neither input contains NaN.
 * [VEKTO-C-018] Input and output buffers are pairwise disjoint.
 * The original NaN counterexample remains the primary result.
 * Each NEON input has three additional readable cells.
 */
int equivalent(size_t batch, const float* input_a, const float* input_b,
 float* out_neon, float* out_rvv, const struct xnn_f32_default_params* params)
/*@ With (X : list fp32) (Y : list fp32) (vf : Z -> Z)
 Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && out_neon != 0 && out_rvv != 0 &&
 no_nan(X) && no_nan(Y) && vsl_ok(E1_RVV_MAXVL, vf) &&
 FloatArray::full(input_a, batch/4, X) * FloatArray::full(input_b, batch/4, Y) *
 FloatArray::undef_full(input_a+batch/4, 3) * FloatArray::undef_full(input_b+batch/4, 3) *
 FloatArray::undef_full(out_neon, batch/4) * FloatArray::undef_full(out_rvv, batch/4)
 Ensure exists (A : list fp32) (B : list fp32), __return == 1 && outputs_related(batch@pre/4, A, B) &&
 FloatArray::full(input_a@pre, batch@pre/4, X) * FloatArray::full(input_b@pre, batch@pre/4, Y) *
 FloatArray::undef_full(input_a@pre+batch@pre/4, 3) * FloatArray::undef_full(input_b@pre+batch@pre/4, 3) *
 FloatArray::full(out_neon@pre, batch@pre/4, A) * FloatArray::full(out_rvv@pre, batch@pre/4, B) */
{
 test_neon(batch, input_a, input_b, out_neon, params);
 test_rvv(batch, input_a, input_b, out_rvv, params) /*@ where vf = vf */;
 return compare_outputs(out_neon, out_rvv, batch/4);
}
