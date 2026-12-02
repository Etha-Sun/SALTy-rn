/* spec.c of the maxpool u8 HVX package: A = xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16 (XNNPACK, x86), B = xnn_u8_maxpool_minmax_ukernel_9p__hvx_u128 (XNNPACK template, HVX instance).
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.  The contracts of the two kernels are in proof/bridge/bridge.c.
 *   Require: output_pixels > 0, channels > 0 (XNNPACK asserts both);
 *            the numeric context of the kernel call (mp_ctx / mp_ctxu, MpModel2.v): sizes below 2^62, the source rows of every kernel element readable
 *            (x86: channels + 15 bytes, HVX: channels + 127 bytes), the pointer table covers (output_pixels - 1) * step + kernel_elements entries,
 *            the output array covers (output_pixels - 1) * output_increment + channels bytes;
 *            input_increment = 8 * step (the byte stride of the pointer table, sizeof(void*) = 8 in the QCP model), output_increment = oinc;
 *            the two output arrays have the same length (their initial contents are arbitrary and independent).
 *   Ensure : both calls return, the two output arrays agree on every byte the kernels write (spec/observation.v: outputs_related),
 *            the inputs and the params struct are unchanged.
 * [VEKTO-C-candidate] X86-over-read / HVX-over-read: both kernels read whole vectors past the last channel (XNN_OOB_READS); XNNPACK guarantees
 *   XNN_EXTRA_BYTES readable bytes after every buffer (include/xnnpack.h: 16 on x86, 128 when XNN_ARCH_HEXAGON), which covers mp_ctx(..., 15) for the x86
 *   kernel and mp_ctx(..., 127) for the HVX kernel (127 <= 128).  Without it the kernels read out of bounds (undefined behaviour).
 * [VEKTO-M-local-aligned] (signed by the user 2026-11-20) the local array `padded` of xnn_load_tail_safe of the x86 kernel is declared aligned(16); the proof uses
 *   one explicit qcp_assume_aligned call (not proved: the compiler honours the attribute).
 * [VEKTO-M-ilp32] (signed by the user 2026-11-22) Hexagon is ILP32, QCP has only the LP64 model: the HVX kernel is proved under LP64 semantics.  Not covered: (1) 32-bit wrap-around
 *   itself, (2) the pointer array (and input_increment = 8 * step) is modelled with 8-byte pointers, the machine has 4-byte pointers.
 * [VEKTO-C-018] the pointer table, the source buffer and the two output arrays are pairwise disjoint (separating conjunction); in-place calls are not covered.
 * Call order: x86 kernel first, HVX kernel second (the shared inputs are only read). */
#include "proof/bridge/bridge.c"

int equivalent(size_t output_pixels, size_t kernel_elements, size_t channels, const uint8_t** input, size_t input_offset, size_t input_pixel_stride,
               uint8_t* output_x, uint8_t* output_h, size_t input_increment, size_t output_increment, const struct xnn_u8_minmax_params* params)
/*@ With (T : list Z) (F : list Z) (OutX : list Z) (OutH : list Z) (fb : Z) (lo : Z) (hi : Z) (step : Z) (oinc : Z)
    Require 0 < output_pixels && 0 < channels &&
            mp_ctxu(T, F, OutX, fb, kernel_elements, input_offset, input_pixel_stride, step, oinc, channels, output_pixels, 15) &&
            mp_ctxu(T, F, OutH, fb, kernel_elements, input_offset, input_pixel_stride, step, oinc, channels, output_pixels, 127) &&
            Zlength(OutX) == Zlength(OutH) && input_increment == 8 * step && output_increment == oinc &&
            0 <= input && input + Zlength(T) < 4611686018427387904 &&
            0 <= output_x && output_x + Zlength(OutX) < 4611686018427387904 &&
            0 <= output_h && output_h + Zlength(OutH) < 4611686018427387904 &&
            params != 0 &&
            PtrArray::full(input, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output_x, Zlength(OutX), OutX) *
            UCharArray::full(output_h, Zlength(OutH), OutH) * store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)
    Ensure exists (LA : list Z) (LB : list Z), __return == 1 && outputs_related(output_pixels@pre, channels@pre, oinc, LA, LB) &&
           PtrArray::full(input@pre, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output_x@pre, Zlength(OutX), LA) *
           UCharArray::full(output_h@pre, Zlength(OutH), LB) * store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */
{
  xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16(output_pixels, kernel_elements, channels, input, input_offset, input_pixel_stride, output_x, input_increment, output_increment, params)
    /*@ where T = T, F = F, Out = OutX, fb = fb, lo = lo, hi = hi, step = step, oinc = oinc */;
  xnn_u8_maxpool_minmax_ukernel_9p__hvx_u128(output_pixels, kernel_elements, channels, input, input_offset, input_pixel_stride, output_h, input_increment, output_increment, params)
    /*@ where T = T, F = F, Out = OutH, fb = fb, lo = lo, hi = hi, step = step, oinc = oinc */;
  return 1;
}
