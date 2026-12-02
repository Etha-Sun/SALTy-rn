/* Bridge layer of the s8-rmin package (A = NEON u32-acc2, B = RVV u8v).
 * Contracts of the two kernels (bodies: the unmodified originals / the tail-undisturbed variant,
 * proved in proof/units) and the comparator. The same contract text is used by the kernel units
 * (checked by proof/check.py). Meaning: rmin/rmax_values(Init, n, A) = min/max(Init, A[0..n)). */
/*@ Import Coq Require Import VekLib.Vspec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (rmin_values : Z -> Z -> list Z -> Z)
               (outputs_related : Z -> Z -> Prop)
               (returned_one : Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;
void xnn_s8_rmin_ukernel__neon_u32_acc2(size_t batch, const int8_t* input, int8_t* output, const void* params)
/*@ With (A : list Z) (Init : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Init && Init <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Init)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmin_values(Init, batch@pre, A)) */;

void xnn_s8_rmin_ukernel__rvv_u8v(size_t batch, const int8_t* input, int8_t* output, const void* params)
/*@ With (A : list Z) (Init : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Init && Init <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Init)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmin_values(Init, batch@pre, A)) */;

int compare_outputs(const int8_t* left, const int8_t* right)
/*@ With (X : Z) (Y : Z)
    Require outputs_related(X, Y) && store(left, char, X) * store(right, char, Y)
    Ensure returned_one(__return) && store(left@pre, char, X) * store(right@pre, char, Y) */
{
  return *left == *right;
}
