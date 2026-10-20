#include <math.h>
/* External-call controls check consequences of the trusted libc contract.
   They do not verify a libc implementation body. */
/*@ requires \eq_float(x,(float)0.0); assigns \nothing;
    ensures zero_value: \eq_float(\result,(float)0.0);
    ensures zero_positive: \sign(\result)==\sign((float)0.0); */
float control_fabs_zero(float x) { return fabsf(x); }
/*@ assigns \nothing;
    ensures positive: \eq_float(\result,(float)0.0) && \sign(\result)==\sign((float)0.0); */
float control_fabs_negative_zero(void) { return fabsf(-0.0f); }
/*@ assigns \nothing;
    ensures positive: \eq_float(\result,(float)0.0) && \sign(\result)==\sign((float)0.0); */
float control_fabs_positive_zero(void) { return fabsf(0.0f); }
/*@ requires \is_finite(x); assigns \nothing;
    ensures finite: \is_finite(\result);
    ensures magnitude: \eq_float(\result,x)||\eq_float(\result,-x);
    ensures positive: \sign(\result)==\sign((float)0.0); */
float control_fabs_finite(float x) { return fabsf(x); }
/*@ requires \is_infinite(x); assigns \nothing;
    ensures infinity: \is_plus_infinity(\result); */
float control_fabs_infinite(float x) { return fabsf(x); }
/*@ requires \is_NaN(x); assigns \nothing;
    ensures nan_class: \is_NaN(\result); */
float control_fabs_nan(float x) { return fabsf(x); }
/*@ requires !\is_NaN(x); assigns \nothing;
    ensures same: \eq_float(\result,x) || \eq_float(\result,-x); */
float control_fabs_twice(float x) { return fabsf(fabsf(x)); }
/*@ assigns \nothing; ensures \true; */
void control_true(void) {}
/*@ assigns \nothing; ensures \false; */
void wrong_false(void) {}
/*@ requires \eq_float(x,(float)0.0); assigns \nothing;
    ensures wrong_sign: \sign(\result)==\sign((float)-1.0); */
float wrong_fabs_zero_sign(float x) { return fabsf(x); }
/*@ assigns \nothing; ensures wrong_value: \eq_float(\result,(float)-1.0); */
float wrong_fabs_negative_one(void) { return fabsf(-1.0f); }
/*@ requires \is_finite(x); assigns \nothing; ensures wrong_nan: \is_NaN(\result); */
float wrong_fabs_finite_nan(float x) { return fabsf(x); }
