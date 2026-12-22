/* C-018 (buffers pairwise disjoint); no NaN, finiteness or sign condition on the input; E1_RVV_MAXVL is 32/64/128 for VLEN128/256/512. */
int equivalent(size_t batch, const float* input, float* left, float* right)
/*@ With (X : list fp32) (vf : Z -> Z)
 Require batch > 0 && batch % 4 == 0 && input != 0 && left != 0 && right != 0 &&
 vsl_ok(E1_RVV_MAXVL, vf) && Zlength(X) == batch / 4 + 3 &&
 FloatArray::full(input, batch / 4 + 3, X) * FloatArray::undef_full(left, batch / 4) *
 FloatArray::undef_full(right, batch / 4)
 Ensure exists (L : list fp32) (R : list fp32), __return == 1 &&
 outputs_related(batch@pre / 4, L, R) &&
 FloatArray::full(input@pre, batch@pre / 4 + 3, X) *
 FloatArray::full(left@pre, batch@pre / 4, L) *
 FloatArray::full(right@pre, batch@pre / 4, R) */
{
 test_neon(batch, input, left, NULL) /*@ where X = X */;
 test_rvv(batch, input, right, NULL) /*@ where X = X, vf = vf */;
 return 1;
}
