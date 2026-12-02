/*@ Import Coq Require Import Qs8Model.ComparatorModel */
/*@ Extern Coq (qs8_cmp_result : Z -> list Z -> list Z -> Prop) */
int compare_bytes(size_t n,const int8_t* a,const int8_t* b)
/*@ With (A : list Z) (B : list Z)
 Require 0 <= n && Zlength(A) == n && Zlength(B) == n &&
 CharArray::full(a,n,A) * CharArray::full(b,n,B)
 Ensure qs8_cmp_result(__return,A,B) &&
 CharArray::full(a@pre,n@pre,A) * CharArray::full(b@pre,n@pre,B) */;
