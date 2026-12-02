typedef unsigned long long size_t;
#define bool _Bool
#define XNN_INLINE
#define XNN_UNPREDICTABLE(c) (c)
void assert(int c) /*@ Require c!=0 && emp Ensure emp */;
/*@ Import Coq Require Import C04Join.JoinModel */
/*@ Extern Coq (c_round_down : Z -> Z -> Z) (c_doz : Z -> Z -> Z) */
XNN_INLINE static size_t doz(size_t a, size_t b) /*@ Require emp Ensure __return==c_doz(a@pre,b@pre) && emp */
{
  return XNN_UNPREDICTABLE(b < a) ? a - b : 0;
}
XNN_INLINE static bool is_po2(size_t n) /*@ Require n==4 && emp Ensure __return==1 && emp */
{
  return (n != 0) && ((n & (n - 1)) == 0);
}
XNN_INLINE static size_t round_down_po2(size_t n, size_t q) /*@ Require q==4 && emp Ensure __return==c_round_down(n@pre,q@pre) && emp */
{
  assert(is_po2(q));
  return n & -q;
}
