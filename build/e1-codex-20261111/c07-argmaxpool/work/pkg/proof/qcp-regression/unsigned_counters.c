typedef unsigned long long size_t;
/*@ Import Coq Require Import CountProof.CountRepair */
/*@ Extern Coq (count_next9 : Z -> Z) (count_remaining : Z -> Z) */
size_t next9(size_t k)
/*@ Require 0 <= k && k <= 18446744073709551615 && emp
    Ensure __return == count_next9(k@pre) && emp */
{ return k > 9 ? k - 9 : 0; }
size_t remaining(size_t pooling_elements)
/*@ Require 1 <= pooling_elements && pooling_elements <= 18446744073709551615 && emp
    Ensure __return == count_remaining(pooling_elements@pre) && emp */
{ return pooling_elements - 1; }
size_t unroll2(size_t k)
/*@ Require 2 < k && k <= 18446744073709551615 && emp
    Ensure __return == k@pre - 2 && emp */
{ return k - 2; }
