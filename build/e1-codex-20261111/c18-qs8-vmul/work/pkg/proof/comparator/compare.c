#include "../strategies/cmp_public/cmp_public_def.h"
typedef signed char int8_t;
typedef unsigned long long size_t;
/*@ Import Coq Require Import Qs8Model.ComparatorModel */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
 (CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (qs8_prefix_eq : list Z -> list Z -> Z -> Prop)
 (qs8_cmp_result : Z -> list Z -> list Z -> Prop) */
/*@ include strategies "cmp_public.strategies" */
int compare_bytes(size_t n,const int8_t* a,const int8_t* b)
/*@ With (A : list Z) (B : list Z)
 Require 0 <= n && Zlength(A) == n && Zlength(B) == n &&
 CharArray::full(a,n,A) * CharArray::full(b,n,B)
 Ensure qs8_cmp_result(__return,A,B) &&
 CharArray::full(a@pre,n@pre,A) * CharArray::full(b@pre,n@pre,B) */
{
 size_t i=0;
 /*@ Inv a == a@pre && b == b@pre && n == n@pre && 0 <= i && i <= n && qs8_prefix_eq(A,B,i) &&
 Zlength(A) == n && Zlength(B) == n &&
 CharArray::full(a,n,A) * CharArray::full(b,n,B) */
 for(;i<n;i++) { if(a[i]!=b[i]) return 0; }
 return 1;
}
