/* [VEKTO-C-018] The inputs and both outputs are pairwise disjoint.
 * [VEKTO-C-017b] Active inputs and differences contain no NaN; no source changes.
 * Each input has n+3 defined readable float cells, covering NEON tail loads.
 * Binary32 RNE; FPCR.FZ=DN=AH=0; RVV frm=RNE; fflags are not observed.
 */
int equivalent(size_t batch, const float* input_a, const float* input_b,
               float* out_neon, float* out_rvv,
               const struct xnn_f32_default_params* params)
/*@ With (X Y : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input_a != 0 && input_b != 0 &&
 out_neon != 0 && out_rvv != 0 && vsl_ok(E1_RVV_MAXVL, vf) && sub_ok(batch / 4, X, Y) &&
 FloatArray::full(input_a, batch / 4 + 3, X) * FloatArray::full(input_b, batch / 4 + 3, Y) *
 FloatArray::undef_full(out_neon, batch / 4) * FloatArray::undef_full(out_rvv, batch / 4)
 Ensure __return == 1 && outputs_related(batch@pre / 4,
 sub_values(batch@pre / 4, X, Y), sub_values(batch@pre / 4, X, Y)) &&
 FloatArray::full(input_a@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(input_b@pre, batch@pre / 4 + 3, Y) *
 FloatArray::full(out_neon@pre, batch@pre / 4, sub_values(batch@pre / 4, X, Y)) *
 FloatArray::full(out_rvv@pre, batch@pre / 4, sub_values(batch@pre / 4, X, Y)) */
{
 test_neon(batch, input_a, input_b, out_neon, params);
 test_rvv(batch, input_a, input_b, out_rvv, params) /*@ where vf = vf */;
 return compare_outputs(out_neon, out_rvv, batch / 4);
}
