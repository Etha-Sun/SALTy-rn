/* Both calls use the frozen original input pointer. C-018 requires disjoint output buffers. */
int equivalent(size_t batch, const float *input_a, const float *input_b,
 float *left, float *right, const struct xnn_f32_default_params *params)
/*@ With (X : list fp32) (c : fp32) (vf : Z -> Z)
 Require 0 < batch && batch % 4 == 0 && input_a != 0 && input_b != 0 && left != 0 && right != 0 &&
   Zlength(X) == batch / 4 && vsl_ok(VLMAX, vf) &&
   FloatArray::full(input_a, batch / 4, X) * FloatArray::undef_full(input_a + batch / 4, 3) *
   store(input_b, float, c) * FloatArray::undef_full(left, batch / 4) * FloatArray::undef_full(right, batch / 4)
 Ensure exists (L : list fp32) (R : list fp32), __return == 1 && outputs_related(batch@pre / 4, L, R) &&
   FloatArray::full(input_a@pre, batch@pre / 4, X) * FloatArray::undef_full(input_a@pre + batch@pre / 4, 3) *
   store(input_b@pre, float, c) * FloatArray::full(left@pre, batch@pre / 4, L) * FloatArray::full(right@pre, batch@pre / 4, R) */
{
 test_neon(batch, input_a, input_b, left, params) /*@ where X = X, B = singleton32(c) */;
 test_rvv(batch, input_a, input_b, right, params) /*@ where X = X, c = c, vf = vf */;
 return 1;
}
