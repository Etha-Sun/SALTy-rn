/* Callee contracts shared by spec.c and the per-kernel proofs (the kernel proofs prove exactly these contracts of the
 * lowered kernel texts; spec.c uses them as call contracts).
 * Both kernels: batch is the byte count of the float input (4 bytes per element) and the element count of the int8
 * output; the output buffer has batch/4 bytes.  The params struct holds scale (float) and output_zero_point (int16). */

void xnn_f32_qs8_vcvt_ukernel__rvv_u2v(size_t batch, const float* input, int8_t* output,
                                       const struct xnn_f32_qs8_cvt_params* restrict params)
/*@ With (A : list fp32) (zp : Z) (sc : fp32)
    Require batch != 0 && batch % 4 == 0 && Zlength(A) == (batch >> 2) && input != 0 && output != 0 &&
            -32768 <= zp && zp <= 32767 &&
            FloatArray::full(input, (batch >> 2), A) * CharArray::undef_full(output, (batch >> 2)) *
            store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp)
    Ensure FloatArray::full(input@pre, (batch@pre >> 2), A) *
           CharArray::full(output@pre, (batch@pre >> 2), cvt_rvv_list(zp, sc, A)) *
           store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp) */;

/* NEON kernel contract (XNN_OOB_READS: the tail iteration loads whole 4-float blocks, at most 3 floats past the end; the
 * contract therefore owns 4 padding floats after the input, whose values do not influence the result). The NEON kernel proof
 * (X-C unit, proof/coq/CvtNeon + genneon.py chunks) establishes exactly this contract. */
void xnn_f32_qs8_vcvt_ukernel__neonv8_u32(size_t batch, const float* input, int8_t* output,
                                          const struct xnn_f32_qs8_cvt_params* restrict params)
/*@ With (A : list fp32) (zp : Z) (sc : fp32)
    Require 0 <= batch && batch != 0 && batch % 4 == 0 && Zlength(A) == (batch >> 2) + 4 && input != 0 && output != 0 && 0 <= input && input + 4 * ((batch >> 2) + 4) <= 2 * 9223372036854775807 + 2 &&
            -32768 <= zp && zp <= 32767 &&
            FloatArray::full(input, (batch >> 2) + 4, A) * CharArray::undef_full(output, (batch >> 2)) *
            store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp)
    Ensure FloatArray::full(input@pre, (batch@pre >> 2) + 4, A) *
           CharArray::full(output@pre, (batch@pre >> 2), cvt_neon_list(zp, sc, sublist(0, (batch@pre >> 2), A))) *
           store(&(params->scalar.scale), float, sc) * store(&(params->scalar.output_zero_point), short, zp) */;
