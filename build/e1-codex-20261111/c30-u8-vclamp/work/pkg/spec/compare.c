int c30_same(size_t n, const uint8_t *a, const uint8_t *b)
/*@ With (Y : list Z)
 Require 0 <= n && UCharArray::full(a, n, Y) * UCharArray::full(b, n, Y)
 Ensure __return == 1 && UCharArray::full(a@pre, n@pre, Y) * UCharArray::full(b@pre, n@pre, Y) */
{
 size_t left = n;
 /*@ Inv Assert 0 <= left && left <= n && n == n@pre && a == a@pre && b == b@pre &&
 UCharArray::full(a,n,Y) * UCharArray::full(b,n,Y) */
 while (left != 0) {
   left -= 1;
   if (a[left] != b[left]) return 0;
 }
 return 1;
}
