/* Callee contracts shared by spec.c and the per-kernel proofs (the kernel proofs prove exactly these contracts of the
 * lowered kernel texts; spec.c uses them as call contracts). The comparator body is proved separately
 * (proof/c/VcvtCmp/comparator.c); here only its contract.
 * Both kernels: batch is the byte count of the int8 input and the float count of the output; the vector main loop
 * reads input[0, batch + 7) (XNN_OOB_READS, over-read of at most 7 bytes) and writes exactly output[0, batch). */

void xnn_qs8_f32_vcvt_ukernel__neon_u32(size_t batch, const int8_t* input, float* output,
                                       const struct xnn_qs8_f32_cvt_params* params)
/*@ With (X : list Z) (zp : Z) (sc : fp32)
    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input != 0 && output != 0 && Zlength(X) == batch + 7 && -128 <= zp && zp <= 127 &&
            CharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) * store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc)
    Ensure exists (L : list fp32), cvt_neon_rel(zp, sc, sublist(0, batch@pre, X), L) &&
           CharArray::full(input@pre, batch@pre + 7, X) *
           FloatArray::full(output@pre, batch@pre, L) * store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc) */;

void xnn_qs8_f32_vcvt_ukernel__avx2_u16(size_t batch, const int8_t* input, float* output,
                                       const struct xnn_qs8_f32_cvt_params* params)
/*@ With (X : list Z) (zp : Z) (sc : fp32)
    Require 0 < batch && batch % sizeof(char) == 0 && batch <= 9223372036854775807 && input != 0 && output != 0 && Zlength(X) == batch + 7 &&
            CharArray::full(input, batch + 7, X) * FloatArray::undef_full(output, batch) * store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc)
    Ensure exists (L : list fp32), cvt_avx_rel(zp, sc, sublist(0, batch@pre, X), L) &&
           CharArray::full(input@pre, batch@pre + 7, X) *
           FloatArray::full(output@pre, batch@pre, L) * store(&(params->scalar.zero_point),int,zp) * store(&(params->scalar.scale),float,sc) */;

int compare_outputs(size_t n, const float *left, const float *right)
/*@ With (L: list fp32) (R: list fp32)
    Require 0 < n && n <= 4611686018427387903 &&
            outputs_related(L,R) && FloatArray::full(left,n,L) * FloatArray::full(right,n,R)
    Ensure __return == 1 && FloatArray::full(left,n,L) * FloatArray::full(right,n,R) */;
