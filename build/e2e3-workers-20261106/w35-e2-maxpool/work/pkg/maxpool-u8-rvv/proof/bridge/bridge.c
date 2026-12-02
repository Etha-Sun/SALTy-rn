/* bridge.c of the maxpool u8 package: the contracts of the two kernels (reviewed part of the trusted base).
 * Each contract below is the contract that the QCP proof of the kernel body establishes (proof/units/x86-kernel.c and proof/units/rvv-vlenN.c);
 * check.py compares them token for token (whitespace-only normalisation) and runs a mutation self-test.  RVV_CAP = VLEN / 4 (the e8m2 lane count),
 * substituted textually by check.py for VLEN 128 / 256 / 512.
 *   x86 : mp_ctx(..., 15)  the source rows are readable for `channels + 15` bytes (XNN_OOB_READS: the SSE kernels load whole 16-byte vectors).
 *   RVV : mp_ctx(..., 0)   the source rows are readable for exactly `channels` bytes; vsl_ok(RVV_CAP, vf) is the RVV 1.0 vsetvl model
 *         (non-deterministic three-segment rule, vf = the oracle of the vl values, tail elements undefined). */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
struct xnn_u8_minmax_params { struct { unsigned int min; unsigned int max; } scalar; };
/*@ Import Coq Require Import Mp.MpModel Mp.MpModel2 */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import Spec.Observation */
/*@ Extern Coq (mp_nv : Z -> Z -> Z) (mp_mul : Z -> Z -> Z) (mp_nx : Z -> Z) (mp_ent : Z -> Z -> Z -> Z) (mp_cur : Z -> Z -> Z -> Z)
               (mp_addr : list Z -> Z -> Z -> Z -> Z -> Z -> Z)
               (mp_ctx : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
               (mp_ctxu : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
               (mp_state : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> list Z)
               (mp_runz : Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> Z -> list Z)
               (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (vsl_ok : Z -> (Z -> Z) -> Prop)
               (outputs_related : Z -> Z -> Z -> list Z -> list Z -> Prop) */
/*@ include strategies "mp_arrays.strategies" */

void xnn_u8_maxpool_minmax_ukernel_9p__sse2_u16(
    size_t output_pixels,
    size_t kernel_elements,
    size_t channels,
    const uint8_t** input,
    size_t input_offset,
    size_t input_pixel_stride,
    uint8_t* output,
    size_t input_increment,
    size_t output_increment,
    const struct xnn_u8_minmax_params* restrict params)
/*@ With (T : list Z) (F : list Z) (Out : list Z) (fb : Z) (lo : Z) (hi : Z) (step : Z) (oinc : Z)
    Require 0 < output_pixels && 0 < channels && mp_ctxu(T, F, Out, fb, kernel_elements, input_offset, input_pixel_stride, step, oinc, channels, output_pixels, 15) && input_increment == 8 * step && output_increment == oinc &&
            0 <= input && input + Zlength(T) < 4611686018427387904 && 0 <= output && output + Zlength(Out) < 4611686018427387904 &&
            params != 0 && PtrArray::full(input, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output, Zlength(Out), Out) * store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)
    Ensure PtrArray::full(input@pre, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output@pre, Zlength(Out), mp_runz(0, T, F, fb, kernel_elements@pre, input_offset@pre, input_pixel_stride@pre, step, oinc, mp_nv(0, lo), mp_nv(0, hi), channels@pre, Out, output_pixels@pre)) * store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */;

void xnn_u8_maxpool_minmax_ukernel_9p__rvv_u2v(
    size_t output_pixels,
    size_t kernel_elements,
    size_t channels,
    const uint8_t** input,
    size_t input_offset,
    size_t input_pixel_stride,
    uint8_t* output,
    size_t input_increment,
    size_t output_increment,
    const struct xnn_u8_minmax_params* restrict params)
/*@ With (T : list Z) (F : list Z) (Out : list Z) (fb : Z) (lo : Z) (hi : Z) (step : Z) (oinc : Z) (vf : Z -> Z)
    Require vsl_ok(RVV_CAP, vf) && 0 < output_pixels && 0 < channels && mp_ctxu(T, F, Out, fb, kernel_elements, input_offset, input_pixel_stride, step, oinc, channels, output_pixels, 0) && input_increment == 8 * step && output_increment == oinc &&
            0 <= input && input + Zlength(T) < 4611686018427387904 && 0 <= output && output + Zlength(Out) < 4611686018427387904 &&
            params != 0 && PtrArray::full(input, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output, Zlength(Out), Out) * store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)
    Ensure PtrArray::full(input@pre, Zlength(T), T) * UCharArray::full(fb, Zlength(F), F) * UCharArray::full(output@pre, Zlength(Out), mp_runz(0, T, F, fb, kernel_elements@pre, input_offset@pre, input_pixel_stride@pre, step, oinc, mp_nv(0, lo), mp_nv(0, hi), channels@pre, Out, output_pixels@pre)) * store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */;
