/* Callee contracts shared by spec.c and the per-kernel proofs (the kernel proofs prove exactly these
 * contracts of the lowered kernel texts; spec.c uses them as call contracts).
 * Both kernels: batch is in bytes, input has batch/4 readable floats, output batch/4 writable floats.
 * The comparator body is proved separately (proof/c/VsigCmp/comparator.c); here only its contract. */

void xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16(size_t batch, const float* input, float* output,
                                                  const struct xnn_f32_default_params* params)
/*@ With (A : list fp32)
    Require batch != 0 && batch % 4 == 0 && Zlength(A) == (batch >> 2) && input != 0 && output != 0 &&
            FloatArray::full(input, (batch >> 2), A) * FloatArray::undef_full(output, (batch >> 2))
    Ensure FloatArray::full(input@pre, (batch@pre >> 2), A) *
           FloatArray::full(output@pre, (batch@pre >> 2), sigm_avx(A)) */;

void xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v(size_t batch, const float* input, float* output,
                                                  const struct xnn_f32_default_params* params)
/*@ With (A : list fp32)
    Require batch != 0 && batch % 4 == 0 && Zlength(A) == (batch >> 2) && input != 0 && output != 0 &&
            FloatArray::full(input, (batch >> 2), A) * FloatArray::undef_full(output, (batch >> 2))
    Ensure FloatArray::full(input@pre, (batch@pre >> 2), A) *
           FloatArray::full(output@pre, (batch@pre >> 2), sigm_rvv(A)) */;

int compare_outputs(size_t n, const float *left, const float *right)
/*@ With (L: list fp32) (R: list fp32)
    Require 0 < n && n <= 4611686018427387903 &&
            outputs_related(L,R) && FloatArray::full(left,n,L) * FloatArray::full(right,n,R)
    Ensure __return == 1 && FloatArray::full(left,n,L) * FloatArray::full(right,n,R) */;
