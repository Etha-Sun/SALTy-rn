int compare_outputs(int8_t* x, int8_t* y, size_t batch)
/*@ With (X : list Z) (Y : list Z)
    Require 0 < batch && batch <= 9223372036854775807 && Zlength(X) == batch && Zlength(Y) == batch && outputs_related(X, Y) && X == Y &&
            CharArray::full(x, batch, X) * CharArray::full(y, batch, Y)
    Ensure __return == 1 && CharArray::full(x@pre, batch@pre, X) * CharArray::full(y@pre, batch@pre, Y) */
{
  size_t i;
  /*@ Inv x == x@pre && y == y@pre && batch == batch@pre && 0 <= i && i <= batch && Zlength(X) == batch && Zlength(Y) == batch && outputs_related(X, Y) && X == Y &&
          CharArray::full(x, batch, X) * CharArray::full(y, batch, Y) */
  for (i = 0; i < batch; i++)
  {
    if (x[i] != y[i]) {
      return 0;
    }
  }
  return 1;
}
