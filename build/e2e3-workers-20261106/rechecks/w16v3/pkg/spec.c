/* qs8-f32-vcvt: A = impl/qs8-f32-vcvt-neon-u32.c::xnn_qs8_f32_vcvt_ukernel__neon_u32 (AArch64 NEON),
 *               B = impl/qs8-f32-vcvt-avx2-u16.c::xnn_qs8_f32_vcvt_ukernel__avx2_u16 (x86 AVX2); both unmodified.
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.
 *   Require: batch is the number of int8 inputs and of float outputs (both kernels count bytes of the input and
 *            elements of the output); 0 < batch (both kernels assert batch != 0).  batch <= 2^61 - 1 so that the
 *            4*batch bytes of one output buffer are ptrdiff-representable [VEKTO-C-候选: object-size bound].
 *            The input buffer holds batch + 7 readable bytes: both kernels are XNN_OOB_READS and the last vector
 *            load reads up to 7 bytes past input[batch)  [VEKTO-C-候选: XNN_OOB_READS padding contract, XNNPACK
 *            requires the caller to provide it].  Two output buffers of batch writable floats; the separating
 *            conjunction makes the three buffers pairwise disjoint.
 *            zero_point is within the int8 range [-128, 127]  [VEKTO-C-候选 C-007: zero points of quantized
 *            int8 tensors; for NEON the vdupq_n_s16(-zp)/vaddw_s8 pair is exact on the whole range
 *            [-32640, 32640], and the original kernels differ outside it, see REPORT.md].
 *            scale is any float (including NaN/Inf/negative/zero).
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: lane-wise numerically equal,
 *            or both NaN; NaN sign/payload not observed).
 * Callee contracts and the comparator are in proof/bridge/bridge.c and proof/c/VcvtCmp/; the gate (proof/check.py)
 * proves every callee body (both kernels, comparator) or takes it from the reviewed intrinsic contract libraries.
 */
int equivalent(size_t batch, const int8_t* input, float* out_neon, float* out_avx, int32_t zero_point, float scale)
/*@ With (X: list Z)
    Require 0 < batch && batch <= 2305843009213693951 && Zlength(X) == batch + 7 &&
            -128 <= zero_point && zero_point <= 127 &&
            input != 0 && out_neon != 0 && out_avx != 0 &&
            CharArray::full(input, batch + 7, X) *
            FloatArray::undef_full(out_neon, batch) * FloatArray::undef_full(out_avx, batch)
    Ensure exists (L: list fp32) (R: list fp32), __return == 1 && outputs_related(L,R) &&
           CharArray::full(input@pre, batch@pre + 7, X) *
           FloatArray::full(out_neon@pre, batch@pre, L) * FloatArray::full(out_avx@pre, batch@pre, R) */
{
  struct xnn_qs8_f32_cvt_params params;
  params.scalar.zero_point = zero_point;
  params.scalar.scale = scale;
  xnn_qs8_f32_vcvt_ukernel__neon_u32(batch, input, out_neon, &params);
  xnn_qs8_f32_vcvt_ukernel__avx2_u16(batch, input, out_avx, &params);
  return compare_outputs(batch, out_neon, out_avx);
}
