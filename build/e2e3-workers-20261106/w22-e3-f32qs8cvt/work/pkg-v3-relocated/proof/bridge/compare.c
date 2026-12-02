int compare_outputs(const int8_t* x, const int8_t* y, size_t n)
/*@ With (X : list Z) (Y : list Z)
    Require 0 <= n && n <= 9223372036854775807 && Zlength(X) == n && Zlength(Y) == n && outputs_related(X, Y) && X == Y &&
            CharArray::full(x, n, X) * CharArray::full(y, n, Y)
    Ensure __return == 1 && CharArray::full(x@pre, n@pre, X) * CharArray::full(y@pre, n@pre, Y) */
{
  size_t i;
  /*@ Inv x == x@pre && y == y@pre && n == n@pre && 0 <= i && i <= n && Zlength(X) == n && Zlength(Y) == n && outputs_related(X, Y) && X == Y &&
          CharArray::full(x, n, X) * CharArray::full(y, n, Y) */
  for (i = 0; i < n; i++)
  {
    if (x[i] != y[i]) {
      return 0;
    }
  }
  return 1;
}
