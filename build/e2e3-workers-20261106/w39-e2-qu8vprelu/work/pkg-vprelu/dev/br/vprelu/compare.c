int compare_outputs(uint8_t* x, uint8_t* y, size_t batch)
/*@ With (X : list Z) (Y : list Z)
    Require 0 < batch && batch <= 9223372036854775807 && Zlength(X) == batch && Zlength(Y) == batch && outputs_related(X, Y) && X == Y &&
            UCharArray::full(x, batch, X) * UCharArray::full(y, batch, Y)
    Ensure __return == 1 && UCharArray::full(x@pre, batch@pre, X) * UCharArray::full(y@pre, batch@pre, Y) */
{
  size_t i;
  /*@ Inv x == x@pre && y == y@pre && batch == batch@pre && 0 <= i && i <= batch && Zlength(X) == batch && Zlength(Y) == batch && outputs_related(X, Y) && X == Y &&
          UCharArray::full(x, batch, X) * UCharArray::full(y, batch, Y) */
  for (i = 0; i < batch; i++)
  {
    if (x[i] != y[i]) {
      return 0;
    }
  }
  return 1;
}
