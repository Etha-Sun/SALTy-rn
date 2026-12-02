/* Callee contracts shared by spec.c and the per-kernel proofs (the kernel proofs prove exactly these
 * contracts of the lowered kernel texts; spec.c uses them as call contracts).
 * Both kernels: batch is in bytes, input has batch/4 readable floats X, output is one float cell holding Init
 * before the call.  NEON: the cell holds rmax_values(Init, batch/4, X) afterwards (the exact maximum, defined in
 * proof/bridge/RmaxF32/Core.v).  AVX: the cell holds some R numerically equal to that maximum (fp32_eq: the sign of a
 * zero result is not determined by the lane maximum order, see EqLink.v).
 * The comparator body is proved separately (proof/c/RmaxCmp/comparator.c); here only its contract. */

void xnn_f32_rmax_ukernel__neon_u16_acc4(size_t batch, const float* input, float* output,
                                         const struct xnn_f32_default_params* params)
/*@ With (X : list fp32) (Init : fp32)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(output, float, Init)
    Ensure FloatArray::full(input@pre, (batch@pre >> 2), X) *
           store(output@pre, float, rmax_values(Init, (batch@pre >> 2), X)) */;

void xnn_f32_rmax_ukernel__avx_u32_acc4(size_t batch, const float* input, float* output,
                                        const struct xnn_f32_default_params* params)
/*@ With (X : list fp32) (Init : fp32)
    Require 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(output, float, Init)
    Ensure exists (R : fp32), fp32_eq(R, rmax_values(Init, (batch@pre >> 2), X)) &&
           FloatArray::full(input@pre, (batch@pre >> 2), X) * store(output@pre, float, R) */;

int compare_outputs(const float* left, const float* right)
/*@ With (X : fp32) (Y : fp32)
    Require outputs_related(X, Y) && store(left, float, X) * store(right, float, Y)
    Ensure __return == 1 && store(left@pre, float, X) * store(right@pre, float, Y) */;
