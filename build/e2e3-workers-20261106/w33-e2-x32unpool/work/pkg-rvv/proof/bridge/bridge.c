/* Contracts of the two kernels as used by spec.c::equivalent.  Each contract is the one under which the body of the kernel is
 * proved (proof/check.py compares it token for token with the contract in the QCP input of that kernel's own proof; the single
 * token VLANES stands for the number of 32-bit lanes of one LMUL-8 register: 32 / 64 / 128 for VLEN 128 / 256 / 512).
 * The windows of the output tensor live in one backing buffer of N words (yb); the pointer table holds the window addresses
 * yb + 4 * Off[j].  The contract result is unpool_ref (proof/coq/UnpoolSpec/UnpoolSpec.v): the fill phase (every window, in order)
 * followed by the scatter phase (word Off[I[t]] + t := X[t], t = 0 .. channels - 1, in order). */
/*@ Extern Coq (InUIntArray::full : Z -> Z -> list Z -> Assertion)
               (IdxUIntArray::full : Z -> Z -> list Z -> Assertion)
               (PtrArray::full : Z -> Z -> list Z -> Assertion)
               (unpool_tab : Z -> list Z -> list Z)
               (unpool_win_ok : list Z -> Z -> Z -> Prop)
               (unpool_idx_ok : list Z -> Z -> Prop)
               (unpool_ref : list Z -> list Z -> list Z -> Z -> Z -> list Z -> list Z)
               (vsl_ok : Z -> (Z -> Z) -> Prop)
               (VLANES : Z)
               (two64 : Z) (two62 : Z) */

void xnn_x32_unpool_ukernel__sse2(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** output)
/*@ With (Off : list Z) (Out : list Z) (X : list Z) (I : list Z) (N : Z) (yb : Z)
    Require 0 < kernel_elements && kernel_elements <= two62 && 0 < channels && channels < two62 &&
            Zlength(Off) == kernel_elements && Zlength(Out) == N && Zlength(X) == channels && Zlength(I) == channels &&
            unpool_win_ok(Off, channels, N) && unpool_idx_ok(I, kernel_elements) &&
            0 <= yb && yb + 4 * N <= two64 &&
            PtrArray::full(output, kernel_elements, unpool_tab(yb, Off)) *
            InUIntArray::full(input, channels, X) *
            IdxUIntArray::full(index, channels, I) *
            UIntArray::full(yb, N, Out)
    Ensure PtrArray::full(output@pre, kernel_elements@pre, unpool_tab(yb, Off)) *
           InUIntArray::full(input@pre, channels@pre, X) *
           IdxUIntArray::full(index@pre, channels@pre, I) *
           UIntArray::full(yb, N, unpool_ref(Off, X, I, fill@pre, channels@pre, Out)) */;

void xnn_x32_unpool_ukernel__rvv(
    size_t kernel_elements,
    size_t channels,
    uint32_t fill,
    const uint32_t* input,
    const uint32_t* index,
    uint32_t** output)
/*@ With (vf : Z -> Z) (Off : list Z) (Out : list Z) (X : list Z) (I : list Z) (N : Z) (yb : Z)
    Require 0 < kernel_elements && kernel_elements <= two62 && 0 < channels && channels < two62 &&
            Zlength(Off) == kernel_elements && Zlength(Out) == N && Zlength(X) == channels && Zlength(I) == channels &&
            unpool_win_ok(Off, channels, N) && unpool_idx_ok(I, kernel_elements) && vsl_ok(VLANES, vf) &&
            0 <= yb && yb + 4 * N <= two64 &&
            PtrArray::full(output, kernel_elements, unpool_tab(yb, Off)) *
            InUIntArray::full(input, channels, X) *
            IdxUIntArray::full(index, channels, I) *
            UIntArray::full(yb, N, Out)
    Ensure PtrArray::full(output@pre, kernel_elements@pre, unpool_tab(yb, Off)) *
           InUIntArray::full(input@pre, channels@pre, X) *
           IdxUIntArray::full(index@pre, channels@pre, I) *
           UIntArray::full(yb, N, unpool_ref(Off, X, I, fill@pre, channels@pre, Out)) */;
