From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma qs8_comparator_borrow : forall p i n L,0<=i<n ->
 CharArray.full p n L |--(p+i*1)#Char|->Znth i L 0 **CharArray.missing_i p i 0 n L.
Proof.
 intros p i n L Hi. pose proof(CharArray.full_split_to_missing_i p i n L 0 Hi) as S.
 unfold StoreCharAsElement.storeA,StoreCharAsElement.sizeA in S. rewrite ?sizeof_char in S. exact S.
Qed.
Print Assumptions qs8_comparator_borrow.
