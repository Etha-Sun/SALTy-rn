int c29_same(size_t n, const int8_t *a, const int8_t *b)
/*@ With (Y : list Z)
 Require 0 <= n && n <= 9223372036854775807 &&
 CharArray::full(a, n, Y) * CharArray::full(b, n, Y)
 Ensure __return == 1 && CharArray::full(a@pre, n@pre, Y) * CharArray::full(b@pre, n@pre, Y) */
{
 size_t i = 0;
 /*@ Inv Assert 0 <= i && i <= n && n == n@pre && a == a@pre && b == b@pre &&
 n <= 9223372036854775807 && CharArray::full(a, n, Y) * CharArray::full(b, n, Y) */
 for (; i < n; i += 1) {
   if (a[i] != b[i]) return 0;
 }
 return 1;
}
