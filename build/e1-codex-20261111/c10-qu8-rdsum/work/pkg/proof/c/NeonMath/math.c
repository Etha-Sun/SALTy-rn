typedef unsigned long long size_t;
/*@ Import Coq Require Import NeonMath.Model */
/*@ Extern Coq (n_min : Z -> Z -> Z) (n_doz : Z -> Z -> Z) */
static inline size_t min(size_t a, size_t b) /*@ Require 0<=a && a<=18446744073709551615 && 0<=b && b<=18446744073709551615 && emp
 Ensure __return==n_min(a,b) && emp */
{ return (!!(b < a)) ? b : a; }
static inline size_t doz(size_t a, size_t b) /*@ Require 0<=a && a<=18446744073709551615 && 0<=b && b<=18446744073709551615 && emp
 Ensure __return==n_doz(a,b) && emp */
{ return (!!(b < a)) ? a - b : 0; }
