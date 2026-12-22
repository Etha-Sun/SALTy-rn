/* The theorem harness calls both frozen kernels through their proved contracts.
 * [VEKTO-C-018] The input, parameter cell and output regions are separated.
 * There is no condition on NaN, infinity, sign or magnitude of the slope or of the input lanes:
 * only the length, the non-null pointers, the buffer layout (including the three readable tail
 * cells of the NEON tail load) and the vsetvl model remain.  The original NaN-free condition
 * [VEKTO-C-017b] is removed.
 * Observation R-000: for every lane the two binary32 results are numerically equal or both NaN.
 * L and R are the real contents of the two output buffers.  The return value is the result of the
 * C comparator compare_outputs (spec/compare.c: x == y or both NaN), proved to return 1.
 */
int equivalent(size_t batch, const float* input, float* out_neon, float* out_rvv,
               const struct xnn_f32_lrelu_params* params)
/*@ With (X : list fp32) (c : fp32) (vf : Z -> Z)
    Require 0 < batch && batch <= 18446744073709551615 && batch % 4 == 0 &&
      input != 0 && out_neon != 0 && out_rvv != 0 &&
      vsl_ok(E1_RVV_MAXVL, vf) && Zlength(X) == batch / 4 &&
      store(&(params->scalar.slope), float, c) *
      FloatArray::full(input, batch/4, X) * FloatArray::undef_full(input + batch/4, 3) *
      FloatArray::undef_full(out_neon, batch/4) * FloatArray::undef_full(out_rvv, batch/4)
    Ensure exists (L : list fp32) (R : list fp32), __return == 1 &&
      outputs_related(batch@pre / 4, L, R) &&
      store(&(params@pre->scalar.slope), float, c) *
      FloatArray::full(input@pre, batch@pre/4, X) * FloatArray::undef_full(input@pre + batch@pre/4, 3) *
      FloatArray::full(out_neon@pre, batch@pre/4, L) * FloatArray::full(out_rvv@pre, batch@pre/4, R) */
{
  test_neon(batch, input, out_neon, params);
  test_rvv(batch, input, out_rvv, params) /*@ where vf = vf */;
  return compare_outputs(out_neon, out_rvv, batch / 4);
}
