#include <math.h>
/* This function checks the actual native Float32.abs binding without calling libc. */
/*@ requires \eq_float(x,(float)0.0);
    requires \sign(x)==\sign((float)-1.0);
    assigns \nothing;
    ensures native_zero: \eq_float(fc_ieee_fabs32(x),(float)0.0);
    ensures native_positive: \sign(fc_ieee_fabs32(x))==\sign((float)0.0);
    ensures native_one: \eq_float(fc_ieee_fabs32((float)-1.0),(float)1.0); */
void control_native_abs(float x) {}
