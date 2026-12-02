/* Exact-byte comparison. This body is shared by QCP and the native replay. */
int compare_outputs(const int8_t* a, const int8_t* b, size_t n)
/*@ With (X:list Z)
 Require 0<=n && n<=(2*9223372036854775807-6) && Zlength(X)==n &&
  0<a && 0<b && a+n<=(2*9223372036854775807+2) && b+n<=(2*9223372036854775807+2) &&
  CharArray::full(a,n,X) * CharArray::full(b,n,X)
 Ensure __return==1 && CharArray::full(a@pre,n@pre,X) * CharArray::full(b@pre,n@pre,X) */
{
  size_t i=0;
  /*@ Inv 0<=i && i<=n && n==n@pre && a==a@pre && b==b@pre &&
   Zlength(X)==n && n<=(2*9223372036854775807-6) &&
   0<a && 0<b && a+n<=(2*9223372036854775807+2) && b+n<=(2*9223372036854775807+2) &&
   CharArray::full(a,n,X) * CharArray::full(b,n,X) */
  for (;i<n;i++) {
    if (a[i]!=b[i]) return 0;
  }
  return 1;
}
