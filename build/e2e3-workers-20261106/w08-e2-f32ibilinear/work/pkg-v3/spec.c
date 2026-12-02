/* f32-ibilinear: A = impl/f32-ibilinear-sse-u8.c (SSE u8), B = impl/f32-ibilinear-rvv-u4v.c (RVV u4v); both unmodified in impl/.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: XNNPACK's preconditions (output_pixels \!= 0, channels \!= 0, channels % sizeof(float) == 0) plus
 *            channels and output_increment given in bytes, the pointer table T (4 row pointers per pixel), the
 *            2 weights per pixel W, one read-only source array F (base fb, m floats) that covers every row window
 *            of every pixel [VEKTO-C-候选 C-008], out_sse and out_rvv: two distinct writable arrays of tot floats
 *            holding the same initial content Out [VEKTO-C-候选 C-013], tot large enough for the output walk.
 *   Ensure : the two output arrays are related by outputs_related (spec/observation.v: numeric equality or both NaN).
 * The callees' contracts are in proof/bridge/bridge.c (bodies: unmodified kernels, proved in proof/units/*).
 */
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

/* [VEKTO-C-候选 C-008] ib_rows_ok: every row window [row address, +channels bytes + 12 bytes) of every pixel lies in the single
 *   read-only array F; the 12-byte (3 float) slack covers the SSE u8 over-read of the last partial vector (XNN_OOB_READS).
 * [VEKTO-C-候选 C-013] out_sse and out_rvv hold the same initial list Out (the kernels leave the gap cells between pixels,
 *   output_increment, untouched, so the observation compares whole arrays only under a common initial content).
 * [VEKTO-C-候选 C-014] the arrays input/T, weights/W, F, out_sse, out_rvv are pairwise separate (`*`): both kernels declare
 *   input, weights and output `restrict` (impl/*.c, line 19-22 / 24-27), so any overlap is undefined behaviour in the call. */
void equivalent(
    size_t output_pixels,
    size_t channels,
    const float** input,
    size_t input_offset,
    const float* weights,
    float* out_sse,
    float* out_rvv,
    size_t output_increment)
/*@ With (T : list Z) (F : list fp32) (W : list fp32) (Out : list fp32) (fb : Z)
    Require 0 < output_pixels && output_pixels <= two62 &&
            0 < channels && channels % 4 == 0 && output_increment % 4 == 0 &&
            Zlength(T) == 4 * output_pixels && Zlength(W) == 2 * output_pixels &&
            ib_geom(channels / 4, output_increment / 4, output_pixels, Zlength(Out)) &&
            ib_rows_ok(T, input_offset, fb, channels / 4, Zlength(F), output_pixels) &&
            0 <= fb && fb + 4 * Zlength(F) <= two64 &&
            0 <= out_sse && (size_t)out_sse + 4 * Zlength(Out) <= two64 &&
            0 <= out_rvv && (size_t)out_rvv + 4 * Zlength(Out) <= two64 &&
            PtrArray::full(input, 4 * output_pixels, T) *
            FloatArray::full(weights, 2 * output_pixels, W) *
            InFloatArray::full(fb, Zlength(F), F) *
            OutFloatArray::full(out_sse, Zlength(Out), Out) *
            OutFloatArray::full(out_rvv, Zlength(Out), Out)
    Ensure exists (R1 : list fp32) (R2 : list fp32),
           outputs_related(R1, R2) &&
           PtrArray::full(input@pre, 4 * output_pixels@pre, T) *
           FloatArray::full(weights@pre, 2 * output_pixels@pre, W) *
           InFloatArray::full(fb, Zlength(F), F) *
           OutFloatArray::full(out_sse@pre, Zlength(Out), R1) *
           OutFloatArray::full(out_rvv@pre, Zlength(Out), R2) */
{
  xnn_f32_ibilinear_ukernel__sse_u8(output_pixels, channels, input, input_offset, weights, out_sse, output_increment);
  xnn_f32_ibilinear_ukernel__rvv_u4v(output_pixels, channels, input, input_offset, weights, out_rvv, output_increment);
}
