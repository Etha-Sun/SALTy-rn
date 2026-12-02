/* Frozen original A and Bopt. [VEKTO-C-007] uint8 zero point.
 * [VEKTO-C-018] Input and both output regions are pairwise disjoint.
 * n+7 input bytes are readable; output capacity is n binary32 elements.
 * sizeof and length facts below restate the byte ABI and array predicate.
 * Scale is unrestricted binary32. Observation is numeric equality or both NaN.
 */
int equivalent(size_t batch, const uint8_t* input, float* out_neon, float* out_rvv,
 const struct xnn_qu8_f32_cvt_params* restrict params)
/*@ With (X : list Z) (zp : Z) (sc : fp32) (vf : Z -> Z)
 Require sizeof(uint8_t) == 1 && batch % sizeof(uint8_t) == 0 &&
 0 < batch && batch <= 4611686018427387903 && Zlength(X) == batch + 7 &&
 input != 0 && out_neon != 0 && out_rvv != 0 && params != 0 &&
 0 <= zp && zp <= 255 && vsl0_ok(E1_RVV_MAXVL, vf) &&
 UCharArray::full(input, batch + 7, X) *
 FloatArray::undef_full(out_neon, batch) * FloatArray::undef_full(out_rvv, batch) *
 store(&(params->scalar.zero_point), int, zp) * store(&(params->scalar.scale), float, sc)
 Ensure exists (A : list fp32) (B : list fp32), __return == 1 &&
 outputs_related(batch@pre, A, B) &&
 UCharArray::full(input@pre, batch@pre + 7, X) *
 FloatArray::full(out_neon@pre, batch@pre, A) * FloatArray::full(out_rvv@pre, batch@pre, B) *
 store(&(params@pre->scalar.zero_point), int, zp) * store(&(params@pre->scalar.scale), float, sc) */
{
 test_neon(batch, input, out_neon, params);
 test_rvv(batch, input, out_rvv, params) /*@ where vf = vf */;
 return compare_outputs(out_neon, out_rvv, batch);
}
