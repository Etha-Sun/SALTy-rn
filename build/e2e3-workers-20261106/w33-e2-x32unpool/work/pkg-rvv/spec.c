/* x32-unpool: A = impl/x32-unpool-sse2.c (XNNPACK SSE2 source, unchanged), B = impl/x32-unpool-rvv.c (RVV 1.0, LMUL 8, frozen target).
 * Review scope of this file: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: two output backing buffers y_a, y_b of N words holding the same initial content Out [VEKTO-C-013]; two pointer tables
 *            tab_a, tab_b of kernel_elements entries whose j-th entry points into y_a (resp. y_b) at the same word offset Off[j]
 *            (windows may be equal or overlap) [VEKTO-M-xu-1]; input X and index I of `channels` words; the six arrays pairwise
 *            separate [VEKTO-C-018]; both loops are do-while loops, so the counts are positive [VEKTO-C-xu-1, VEKTO-C-xu-2];
 *            every window lies inside its buffer [VEKTO-C-xu-3]; every index is below kernel_elements [VEKTO-C-xu-4];
 *            vsl_ok(VLANES, vf): the RVV 1.0 vsetvl model (non-deterministic three-segment rule), VLANES = lanes of one LMUL-8 register
 *            (32 / 64 / 128 for VLEN 128 / 256 / 512; each VLEN is proved separately).
 *   Ensure : the two output buffers are related by outputs_related (spec/observation.v: equality of the whole buffers).
 * Environment premises (ledger.json): x86 SSE2 (no MXCSR use: integer data only); RVV 1.0.
 * The contracts of the two callees are in proof/bridge/bridge.c (identical to the contracts under which their bodies are proved).
 */
#include "proof/bridge/bridge.c"
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */

/* [VEKTO-C-xu-1] candidate: kernel_elements >= 1. Source category: XNNPACK runtime enforced (src/operators/unpooling-nhwc.c rejects
 *   pooling_size == 0). Excludes: the do-while body runs once and the decrement wraps to SIZE_MAX (out-of-bounds writes).
 * [VEKTO-C-xu-2] candidate: 1 <= channels < 2^62. Source category: XNNPACK runtime enforced for channels >= 1 (unpooling-nhwc.c);
 *   the upper bound is C undefined behaviour (object size bounded by PTRDIFF_MAX: a window of 2^62 words cannot exist; the scatter
 *   loop's byte offset 4 * t would otherwise wrap at 2^64).
 * [VEKTO-C-xu-3] candidate: unpool_win_ok(Off, channels, N): every window [Off[j], Off[j] + channels) lies inside the buffer.
 *   Source category: C undefined behaviour (object bounds); callers build windows inside the output tensor.
 * [VEKTO-C-xu-4] candidate: unpool_idx_ok(I, kernel_elements): every index < kernel_elements. Source category: C undefined behaviour
 *   (output[index] reads outside the pointer table); callers take it from the max-pool argmax; the kernel has no assert for it.
 * [VEKTO-M-xu-1] candidate (modelling choice): all windows lie in one backing buffer, offsets arbitrary (equal or overlapping windows
 *   are allowed, which is why the order of the writes matters and is modelled).
 * [VEKTO-C-013] both buffers hold the same initial content (the whole buffer is observed).
 * [VEKTO-C-018] the arrays are pairwise separate (no in-place call is covered). */
void equivalent(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** tab_a,
    uint32_t** tab_b,
    uint32_t* y_a,
    uint32_t* y_b)
/*@ With (vf : Z -> Z) (Off : list Z) (Out : list Z) (X : list Z) (I : list Z) (N : Z)
    Require 0 < kernel_elements && kernel_elements <= two62 &&
            0 < channels && channels < two62 &&
            Zlength(Off) == kernel_elements && Zlength(Out) == N &&
            Zlength(X) == channels && Zlength(I) == channels &&
            unpool_win_ok(Off, channels, N) && unpool_idx_ok(I, kernel_elements) && vsl_ok(VLANES, vf) &&
            0 <= y_a && (size_t)y_a + 4 * N <= two64 &&
            0 <= y_b && (size_t)y_b + 4 * N <= two64 &&
            PtrArray::full(tab_a, kernel_elements, unpool_tab(y_a, Off)) *
            PtrArray::full(tab_b, kernel_elements, unpool_tab(y_b, Off)) *
            InUIntArray::full(input, channels, X) *
            IdxUIntArray::full(index, channels, I) *
            UIntArray::full(y_a, N, Out) *
            UIntArray::full(y_b, N, Out)
    Ensure exists (Ra : list Z) (Rb : list Z),
           outputs_related(Ra, Rb) &&
           PtrArray::full(tab_a@pre, kernel_elements@pre, unpool_tab(y_a@pre, Off)) *
           PtrArray::full(tab_b@pre, kernel_elements@pre, unpool_tab(y_b@pre, Off)) *
           InUIntArray::full(input@pre, channels@pre, X) *
           IdxUIntArray::full(index@pre, channels@pre, I) *
           UIntArray::full(y_a@pre, N, Ra) *
           UIntArray::full(y_b@pre, N, Rb) */
{
  /* the `where` comments only name the ghost arguments of each call (QCP cannot invert unpool_tab; both buffers have the same shape) */
  xnn_x32_unpool_ukernel__sse2(kernel_elements, channels, fill, input, index, tab_a)
      /*@ where yb = y_a, Off = Off, Out = Out, X = X, I = I, N = N */;
  xnn_x32_unpool_ukernel__rvv(kernel_elements, channels, fill, input, index, tab_b)
      /*@ where yb = y_b, vf = vf, Off = Off, Out = Out, X = X, I = I, N = N */;
}
