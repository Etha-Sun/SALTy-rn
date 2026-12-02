/* A = frozen original NEON; Bopt = frozen optimized RVV.
 * [VEKTO-C-018] Input and the two output regions are disjoint, as expressed by *.
 * The NEON padding contains three readable, undefined float cells.
 * No restriction on binary32 input values. FPCR/frm is RN, with FZ=DN=AH=0.
 * E1_RVV_MAXVL is substituted in annotations by VLEN/4 for each proof unit.
 * Callee declarations/contracts are extracted verbatim from the proved units.
 */
int equivalent(size_t batch, const float* input, float* out_neon, float* out_rvv,
               const struct xnn_f32_default_params* restrict params)
/*@ With (X : list fp32) (vf : Z -> Z)
    Require 0 < batch && batch % 4 == 0 && input != 0 && out_neon != 0 && out_rvv != 0 &&
      vsl_ok(E1_RVV_MAXVL, vf) &&
      FloatArray::full(input, batch / 4, X) *
      FloatArray::undef_full(input + batch / 4, 3) *
      FloatArray::undef_full(out_neon, batch / 4) * FloatArray::undef_full(out_rvv, batch / 4)
    Ensure exists (A : list fp32) (B : list fp32), __return == 1 &&
      outputs_related(batch@pre / 4, A, B) &&
      FloatArray::full(input@pre, batch@pre / 4, X) *
      FloatArray::undef_full(input@pre + batch@pre / 4, 3) *
      FloatArray::full(out_neon@pre, batch@pre / 4, A) *
      FloatArray::full(out_rvv@pre, batch@pre / 4, B) */
{
  test_neon(batch, input, out_neon, params);
  test_rvv(batch, input, out_rvv, params) /*@ where vf = vf */;
  return compare_outputs(out_neon, out_rvv, batch / 4);
}
