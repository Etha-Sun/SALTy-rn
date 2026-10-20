#include "unit.c"
/*@ assigns \nothing; ensures relation: same_float(fc_ieee_fabs32(x),L_fabsf(x)); */
void abs_relation_all(float x) {}
/*@ requires \is_finite(x); assigns \nothing; ensures relation: same_float(fc_ieee_fabs32(x),L_fabsf(x)); */
void abs_relation_finite(float x) {}
/*@ requires \is_NaN(x); assigns \nothing; ensures relation: same_float(fc_ieee_fabs32(x),L_fabsf(x)); */
void abs_relation_nan(float x) {}
/*@ requires \is_infinite(x); assigns \nothing; ensures relation: same_float(fc_ieee_fabs32(x),L_fabsf(x)); */
void abs_relation_infinite(float x) {}
/*@ requires \eq_float(x,(float)0.0); assigns \nothing; ensures relation: same_float(fc_ieee_fabs32(x),L_fabsf(x)); */
void abs_relation_zero(float x) {}
