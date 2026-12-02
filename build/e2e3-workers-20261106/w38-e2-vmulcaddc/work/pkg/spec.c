/* spec.c: equivalence of the XNNPACK f32-vmulcaddc-minmax kernels (pinned XNNPACK 867d5a34)

     source  xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x     (x86, SSE, impl/f32-vmulcaddc-c4-minmax-sse-2x.c, verbatim)
     target  xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x     (RISC-V Vector, impl/f32-vmulcaddc-c4-minmax-rvv-2x.c, newly written, algorithm of the source)

   The only function is `equivalent`: it runs both kernels on the same input and weights, each into its own output buffer, and
   states that the two outputs are related by mem_related (spec/observation.v): every written cell numerically equal or both NaN
   (+0/-0 not distinguished), every unwritten cell untouched.  VLMAX_E32M1 is the number of 32-bit lanes of one vector register at
   the VLEN under test (4, 8 or 16 for VLEN 128, 256, 512); proof/check.py instantiates this file once per VLEN.  The kernel
   contracts that `equivalent` calls are the contracts the kernels are proved against (proof/check.py compares them text for text).

   Input domain (conjuncts of Require):
     [VEKTO-C-035] candidate: the clamp bounds are not NaN (vm_nn(lo) && vm_nn(hi)).  Class: XNNPACK enforces it at run time
         (convolution-nhwc.c:922-942, an explicit check, not an assert).  Excludes: x86 maxps/minps return the second operand
         when a bound is NaN, RVV vfmax/vfmin return the non-NaN operand, so the original kernels differ for NaN bounds; the
         difference is reproduced at C/QEMU level by target-gen/run_diff.sh (mode nanbounds) and checked by proof/check.py.
         NaN in input and weights is allowed and needs no condition.
     [VEKTO-C-014] output buffers do not overlap each other, input, weights or params: expressed by the separating conjunction.
         Both kernels declare their pointers restrict.
     [VEKTO-C-032] over-read window (XNN_OOB_READS family): the input array has (rows - 1) * isf + 4 * nt floats, the weights
         array 8 * nt floats (nt = ceil(cf / 4), 4 scales then 4 biases per tile); floats beyond `channels` in the last tile are
         read but never stored, and their values do not matter.
     modelling premises (listed in ledger.json): rows >= 1, channels = 4 * cf (cf >= 1), strides are whole floats and >= cf,
         all sizes <= 2^60, pointers are unsigned 64-bit values that do not wrap, weights % 16 == 0 (SSE aligned load),
         vsl_ok(VLMAX_E32M1, vf): vf is any function the RVV 1.0 vsetvl rules allow (non-deterministic vl, arbitrary tail).
     Performance is not part of this specification (the RVV target uses vl = 4 per tile at every VLEN). */
#include <stddef.h>

struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };

void xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x(size_t rows, size_t channels, const float* restrict input, size_t input_stride,
                                                 const float* restrict weights, float* restrict output, size_t output_stride,
                                                 const struct xnn_f32_minmax_params* restrict params);
void xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x(size_t rows, size_t channels, const float* restrict input, size_t input_stride,
                                                 const float* restrict weights, float* restrict output, size_t output_stride,
                                                 const struct xnn_f32_minmax_params* restrict params);

void equivalent(size_t rows, size_t channels, const float* input, size_t input_stride, const float* weights,
                float* output_x, float* output_r, size_t output_stride, const struct xnn_f32_minmax_params* params)
/*@ With (X : list fp32) (W : list fp32) (lo : fp32) (hi : fp32) (vf : Z -> Z) (cf : Z) (isf : Z) (osf : Z) (nt : Z)
    Require 0 < rows && rows <= 1152921504606846976 && 0 < cf && cf <= 1152921504606846976 && channels == 4 * cf && channels % 4 == 0 && input_stride == 4 * isf && output_stride == 4 * osf && cf <= isf && cf <= osf && isf <= 1152921504606846976 && osf <= 1152921504606846976 && cf <= 4 * nt && 4 * nt <= cf + 3 && Zlength(X) == ((rows - 1) * isf + 4 * nt) && Zlength(W) == (8 * nt) && vm_nn(lo) && vm_nn(hi) && vsl_ok(VLMAX_E32M1, vf) && 0 <= input && 0 <= output_r && 0 <= weights && input + (((rows - 1) * isf + 4 * nt) + 2 * isf) <= 18446744073709551615 && output_r + (((rows - 1) * osf + cf) + 2 * osf) <= 18446744073709551615 && weights + (8 * nt) <= 18446744073709551615 && 0 < rows && rows <= 1152921504606846976 && 0 < cf && cf <= 1152921504606846976 && channels == 4 * cf && channels % 4 == 0 && input_stride == 4 * isf && output_stride == 4 * osf && cf <= isf && cf <= osf && isf <= 1152921504606846976 && osf <= 1152921504606846976 && cf <= 4 * nt && 4 * nt <= cf + 3 && Zlength(X) == ((rows - 1) * isf + 4 * nt) && Zlength(W) == (8 * nt) && weights % 16 == 0 && vm_nn(lo) && vm_nn(hi) && 0 <= input && 0 <= output_x && 0 <= weights && input + (((rows - 1) * isf + 4 * nt) + 2 * isf) <= 18446744073709551615 && output_x + (((rows - 1) * osf + cf) + 2 * osf) <= 18446744073709551615 && weights + (8 * nt) <= 18446744073709551615 &&
            FloatArray::full(input, ((rows - 1) * isf + 4 * nt), X) * FloatArray::full(weights, (8 * nt), W) *
            FloatArray::undef_full(output_x, ((rows - 1) * osf + cf)) * FloatArray::undef_full(output_r, ((rows - 1) * osf + cf)) *
            store(&(params->scalar.min), float, lo) * store(&(params->scalar.max), float, hi)
    Ensure mem_related(vx_final(X, W, lo, hi, rows@pre, cf, isf, osf, ((rows@pre - 1) * osf + cf)), vm_final(X, W, lo, hi, rows@pre, cf, isf, osf, ((rows@pre - 1) * osf + cf))) &&
           FloatArray::full(input@pre, ((rows@pre - 1) * isf + 4 * nt), X) * FloatArray::full(weights@pre, (8 * nt), W) *
           FloatArray::mixed_full(output_x@pre, ((rows@pre - 1) * osf + cf), vx_final(X, W, lo, hi, rows@pre, cf, isf, osf, ((rows@pre - 1) * osf + cf))) *
           FloatArray::mixed_full(output_r@pre, ((rows@pre - 1) * osf + cf), vm_final(X, W, lo, hi, rows@pre, cf, isf, osf, ((rows@pre - 1) * osf + cf))) *
           store(&(params@pre->scalar.min), float, lo) * store(&(params@pre->scalar.max), float, hi) */
{
  xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x(rows, channels, input, input_stride, weights, output_x, output_stride, params);
  xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x(rows, channels, input, input_stride, weights, output_r, output_stride, params) /*@ where vf = vf */;
}
