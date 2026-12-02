/* Numeric equality or both NaN, matching C28.Observation and the E1 observation. */
int compare_outputs(const float* x, const float* y, size_t n)
/*@ With (X : list fp32) (Y : list fp32)
    Require 0 <= n && Zlength(X) == n && Zlength(Y) == n &&
      FloatArray::full(x, n, X) * FloatArray::full(y, n, Y)
    Ensure comparison_result(n@pre, X, Y, __return) &&
      FloatArray::full(x@pre, n@pre, X) * FloatArray::full(y@pre, n@pre, Y) */
{
  size_t i;
  /*@ Inv x == x@pre && y == y@pre && n == n@pre &&
      0 <= i && i <= n && Zlength(X) == n && Zlength(Y) == n && prefix_related(i, X, Y) &&
      FloatArray::full(x, n, X) * FloatArray::full(y, n, Y) */
  for (i = 0; i < n; i++) {
    if (!(x[i] == y[i] || (x[i] != x[i] && y[i] != y[i]))) {
      return 0;
    }
  }
  return 1;
}
