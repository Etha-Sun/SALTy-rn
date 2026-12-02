/* The theorem harness calls both frozen kernels through their proved contracts.
 * [VEKTO-C-018] The input, parameter cell and output regions are separated.
 * [VEKTO-C-017b] Active inputs and their computed products contain no NaN.
 * The postcondition observes exact binary32 values, including signed zero.
 * Callee contracts are extracted verbatim from the independently proved units.
 */
void equivalent(size_t batch, const float* input, float* out_neon, float* out_rvv,
                const struct xnn_f32_lrelu_params* params)
/*@ With (X : list fp32) (c : fp32) (vf : Z -> Z)
    Require 0 < batch && batch <= 18446744073709551615 && batch % 4 == 0 &&
      input != 0 && out_neon != 0 && out_rvv != 0 &&
      vsl_ok(E1_RVV_MAXVL, vf) && lrelu_ok(batch/4,c,X) &&
      store(&(params->scalar.slope), float, c) *
      FloatArray::full(input, batch/4, X) * FloatArray::undef_full(input + batch/4, 3) *
      FloatArray::undef_full(out_neon, batch/4) * FloatArray::undef_full(out_rvv, batch/4)
    Ensure store(&(params@pre->scalar.slope), float, c) *
      FloatArray::full(input@pre, batch@pre/4, X) * FloatArray::undef_full(input@pre + batch@pre/4, 3) *
      FloatArray::full(out_neon@pre, batch@pre/4, lrelu_values(c,sublist(0,batch@pre/4,X))) *
      FloatArray::full(out_rvv@pre, batch@pre/4, lrelu_values(c,sublist(0,batch@pre/4,X))) */
{
  test_neon(batch, input, out_neon, params);
  test_rvv(batch, input, out_rvv, params) /*@ where vf = vf */;
}
