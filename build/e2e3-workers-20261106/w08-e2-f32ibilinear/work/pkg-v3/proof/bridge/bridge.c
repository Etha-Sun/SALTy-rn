/* Bridge layer of the f32-ibilinear package (A = SSE u8, B = RVV u4v).
 * Contains the contracts of the two kernels (bodies: the original sources, proved in proof/units/*) and nothing else.
 * The same contract text is used by the kernel units (proof/check.py checks that they coincide up to whitespace).
 * Functional meaning: ib_run (proof/bridge/IbSpec/IbSpec.v). */
/*@ Import Coq Require Import IbSpec.IbSpec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
               (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
               (InFloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (OutFloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (PtrArray::seg : Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full : Z -> Z -> Assertion)
               (UIntArray::undef_seg : Z -> Z -> Z -> Assertion)
               (UIntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (ib_addr : list Z -> Z -> Z -> Z)
               (ib_run : list Z -> list fp32 -> list fp32 -> list fp32 -> Z -> Z -> Z -> Z -> Z -> list fp32)
               (ib_state : list Z -> list fp32 -> list fp32 -> list fp32 -> Z -> Z -> Z -> Z -> Z -> Z -> list fp32)
               (ib_rows_ok : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
               (ib_geom : Z -> Z -> Z -> Z -> Prop)
               (ib_write : list fp32 -> Z -> list fp32 -> list fp32)
               (fz : fp32)
               (fp32_is : fp32 -> fp32 -> Prop)
               (outputs_related : list fp32 -> list fp32 -> Prop)
               (two64 : Z) (two62 : Z) (wrap64 : Z -> Z) */
typedef unsigned long long size_t;
/*@ include strategies "float_array.strategies" */
/*@ include strategies "ptr_array.strategies" */

void xnn_f32_ibilinear_ukernel__sse_u8(
    size_t output_pixels,
    size_t channels,
    const float** input,
    size_t input_offset,
    const float* weights,
    float* output,
    size_t output_increment)
/*@ With (T : list Z) (F : list fp32) (W : list fp32) (Out : list fp32) (fb : Z)
    Require 0 < output_pixels && output_pixels <= two62 &&
            0 < channels && channels % 4 == 0 && output_increment % 4 == 0 &&
            Zlength(T) == 4 * output_pixels && Zlength(W) == 2 * output_pixels &&
            ib_geom(channels / 4, output_increment / 4, output_pixels, Zlength(Out)) &&
            ib_rows_ok(T, input_offset, fb, channels / 4, Zlength(F), output_pixels) &&
            0 <= fb && fb + 4 * Zlength(F) <= two64 &&
            0 <= output && (size_t)output + 4 * Zlength(Out) <= two64 &&
            PtrArray::full(input, 4 * output_pixels, T) *
            FloatArray::full(weights, 2 * output_pixels, W) *
            InFloatArray::full(fb, Zlength(F), F) *
            OutFloatArray::full(output, Zlength(Out), Out)
    Ensure PtrArray::full(input@pre, 4 * output_pixels@pre, T) *
           FloatArray::full(weights@pre, 2 * output_pixels@pre, W) *
           InFloatArray::full(fb, Zlength(F), F) *
           OutFloatArray::full(output@pre, Zlength(Out),
              ib_run(T, F, W, Out, input_offset@pre, fb, channels@pre / 4, output_increment@pre / 4, output_pixels@pre)) */;

void xnn_f32_ibilinear_ukernel__rvv_u4v(
    size_t output_pixels,
    size_t channels,
    const float** input,
    size_t input_offset,
    const float* weights,
    float* output,
    size_t output_increment)
/*@ With (T : list Z) (F : list fp32) (W : list fp32) (Out : list fp32) (fb : Z)
    Require 0 < output_pixels && output_pixels <= two62 &&
            0 < channels && channels % 4 == 0 && output_increment % 4 == 0 &&
            Zlength(T) == 4 * output_pixels && Zlength(W) == 2 * output_pixels &&
            ib_geom(channels / 4, output_increment / 4, output_pixels, Zlength(Out)) &&
            ib_rows_ok(T, input_offset, fb, channels / 4, Zlength(F), output_pixels) &&
            0 <= fb && fb + 4 * Zlength(F) <= two64 &&
            0 <= output && (size_t)output + 4 * Zlength(Out) <= two64 &&
            PtrArray::full(input, 4 * output_pixels, T) *
            FloatArray::full(weights, 2 * output_pixels, W) *
            InFloatArray::full(fb, Zlength(F), F) *
            OutFloatArray::full(output, Zlength(Out), Out)
    Ensure PtrArray::full(input@pre, 4 * output_pixels@pre, T) *
           FloatArray::full(weights@pre, 2 * output_pixels@pre, W) *
           InFloatArray::full(fb, Zlength(F), F) *
           OutFloatArray::full(output@pre, Zlength(Out),
              ib_run(T, F, W, Out, input_offset@pre, fb, channels@pre / 4, output_increment@pre / 4, output_pixels@pre)) */;
