/* Bridge layer of the u8-rminmax package (A = NEON u32-acc2, B = RVV u8v).
 * Contracts of the two kernels (bodies: the unmodified originals / the tail-undisturbed variant,
 * proved in proof/units) and the comparator. The same contract text is used by the kernel units
 * (checked by proof/check.py). Meaning: rmin/rmax_values(Init, n, A) = min/max(Init, A[0..n)). */
/*@ Import Coq Require Import VekLib.Vspec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (rmin_values : Z -> Z -> list Z -> Z)
               (rmax_values : Z -> Z -> list Z -> Z)
               (outputs_related : Z -> Z -> Prop)
               (returned_one : Z -> Prop) */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
void xnn_u8_rminmax_ukernel__neon_u32_acc2(size_t batch, const uint8_t* input, uint8_t* output, const void* params)
/*@ With (A : list Z) (Imin : Z) (Imax : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            0 <= Imin && Imin <= 255 && 0 <= Imax && Imax <= 255 &&
            UCharArray::full(input, batch, A) * store(output, unsigned char, Imin) * store(output + 1, unsigned char, Imax)
    Ensure UCharArray::full(input@pre, batch@pre, A) *
           store(output@pre, unsigned char, rmin_values(Imin, batch@pre, A)) *
           store(output@pre + 1, unsigned char, rmax_values(Imax, batch@pre, A)) */;

void xnn_u8_rminmax_ukernel__rvv_u8v(size_t batch, const uint8_t* input, uint8_t* output, const void* params)
/*@ With (A : list Z) (Imin : Z) (Imax : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            0 <= Imin && Imin <= 255 && 0 <= Imax && Imax <= 255 &&
            UCharArray::full(input, batch, A) * store(output, unsigned char, Imin) * store(output + 1, unsigned char, Imax)
    Ensure UCharArray::full(input@pre, batch@pre, A) *
           store(output@pre, unsigned char, rmin_values(Imin, batch@pre, A)) *
           store(output@pre + 1, unsigned char, rmax_values(Imax, batch@pre, A)) */;

int compare_outputs2(const uint8_t* left, const uint8_t* right)
/*@ With (X0 : Z) (X1 : Z) (Y0 : Z) (Y1 : Z)
    Require outputs_related(X0, Y0) && outputs_related(X1, Y1) &&
            store(left, unsigned char, X0) * store(left + 1, unsigned char, X1) * store(right, unsigned char, Y0) * store(right + 1, unsigned char, Y1)
    Ensure returned_one(__return) &&
           store(left@pre, unsigned char, X0) * store(left@pre + 1, unsigned char, X1) * store(right@pre, unsigned char, Y0) * store(right@pre + 1, unsigned char, Y1) */
{
  return *left == *right && left[1] == right[1];
}
