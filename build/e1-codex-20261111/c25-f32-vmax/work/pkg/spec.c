/* Frozen A/Bopt; [VEKTO-C-017] excludes NaN inputs by the user's P-NaN policy.
 * [VEKTO-C-018] Separate input/output resources. Three readable padding cells per input.
 * FPCR FZ=DN=AH=0, frm=RNE; binary32, LP64, little endian. Flags are not observed.
 */
int equivalent(size_t batch, const float* input_a, const float* input_b,
 float* out_neon, float* out_rvv, const struct xnn_f32_default_params* restrict params)
/*@ With (X : list fp32) (B : list fp32) (vf : Z -> Z)
 Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 &&
 out_neon != 0 && out_rvv != 0 && vsl_ok(E1_RVV_MAXVL, vf) && no_nan(X) && no_nan(B) &&
 FloatArray::full(input_a, batch / 4, X) * FloatArray::full(input_b, batch / 4, B) *
 FloatArray::undef_full(input_a + batch / 4, 3) * FloatArray::undef_full(input_b + batch / 4, 3) *
 FloatArray::undef_full(out_neon, batch / 4) * FloatArray::undef_full(out_rvv, batch / 4)
 Ensure exists (A : list fp32) (D : list fp32), __return == 1 &&
 outputs_related(batch@pre / 4, A, D) &&
 FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::full(input_b@pre, batch@pre / 4, B) *
 FloatArray::undef_full(input_a@pre + batch@pre / 4, 3) * FloatArray::undef_full(input_b@pre + batch@pre / 4, 3) *
 FloatArray::full(out_neon@pre, batch@pre / 4, A) * FloatArray::full(out_rvv@pre, batch@pre / 4, D) */
{
 test_neon(batch, input_a, input_b, out_neon, params);
 test_rvv(batch, input_a, input_b, out_rvv, params) /*@ where vf = vf */;
 return compare_outputs(out_neon, out_rvv, batch / 4);
}
