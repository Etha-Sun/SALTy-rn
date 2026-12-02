/* Bridge layer of the s8-rminmax package (A = NEON u32-acc2, B = RVV u8v).
 * Contracts of the two kernels (bodies: the unmodified originals / the tail-undisturbed variant,
 * proved in proof/units) and the comparator. The same contract text is used by the kernel units
 * (checked by proof/check.py). Meaning: rmin/rmax_values(Init, n, A) = min/max(Init, A[0..n)). */
/*@ Import Coq Require Import VekLib.Vspec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (rmin_values : Z -> Z -> list Z -> Z)
               (rmax_values : Z -> Z -> list Z -> Z)
               (outputs_related : Z -> Z -> Prop)
               (returned_one : Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;
void xnn_s8_rminmax_ukernel__neon_u32_acc2(size_t batch, const int8_t* input, int8_t* output, const void* params)
/*@ With (A : list Z) (Imin : Z) (Imax : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Imin && Imin <= 127 && -128 <= Imax && Imax <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Imin) * store(output + 1, char, Imax)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmin_values(Imin, batch@pre, A)) *
           store(output@pre + 1, char, rmax_values(Imax, batch@pre, A)) */;

void xnn_s8_rminmax_ukernel__rvv_u8v(size_t batch, const int8_t* input, int8_t* output, const void* params)
/*@ With (A : list Z) (Imin : Z) (Imax : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Imin && Imin <= 127 && -128 <= Imax && Imax <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Imin) * store(output + 1, char, Imax)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmin_values(Imin, batch@pre, A)) *
           store(output@pre + 1, char, rmax_values(Imax, batch@pre, A)) */;

int compare_outputs2(const int8_t* left, const int8_t* right)
/*@ With (X0 : Z) (X1 : Z) (Y0 : Z) (Y1 : Z)
    Require outputs_related(X0, Y0) && outputs_related(X1, Y1) &&
            store(left, char, X0) * store(left + 1, char, X1) * store(right, char, Y0) * store(right + 1, char, Y1)
    Ensure returned_one(__return) &&
           store(left@pre, char, X0) * store(left@pre + 1, char, X1) * store(right@pre, char, Y0) * store(right@pre + 1, char, Y1) */
{
  return *left == *right && left[1] == right[1];
}
