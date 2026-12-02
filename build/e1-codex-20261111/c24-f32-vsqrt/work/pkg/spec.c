/* C-017b/C-018; E1_RVV_MAXVL is 32/64/128 for VLEN128/256/512. */
int equivalent(size_t batch, const float* input, float* left, float* right)
/*@ With (X : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input != 0 && left != 0 && right != 0 &&
 vsl_ok(E1_RVV_MAXVL, vf) && sqrt_ok(batch / 4, X) &&
 FloatArray::full(input, batch / 4 + 3, X) * FloatArray::undef_full(left, batch / 4) *
 FloatArray::undef_full(right, batch / 4)
 Ensure __return == 1 &&
 FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(left@pre, batch@pre / 4, sqrt_values(batch@pre / 4, X)) *
 FloatArray::full(right@pre, batch@pre / 4, sqrt_values(batch@pre / 4, X)) */
{
 test_neon(batch, input, left, NULL) /*@ where X = X */;
 test_rvv(batch, input, right, NULL) /*@ where X = X, vf = vf */;
 return 1;
}
