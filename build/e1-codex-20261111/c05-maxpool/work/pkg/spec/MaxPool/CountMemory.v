From Coq Require Import ZArith Lia.
From MaxPool Require Import InputDomain MemoryFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

(* A derived bound, not an additional Require or a small-K restriction:
   all pointer-table cells must fit in the 64-bit address space. *)
Lemma mp_pointer_table_bounds_K : forall PT table K,
  0<=K -> mp_ptr_window PT table (mp_pointer_count K) ->
  mp_ptr_data PT |-- “ K <= 2305843009213693951 ” && mp_ptr_data PT.
Proof.
  intros PT table K HK [Ht [Hn Hcells]].
  set (nslots := mp_pointer_count K) in *.
  assert (HN : 0<nslots) by (unfold nslots,mp_pointer_count; lia).
  assert (HKslots : K<=nslots) by (unfold nslots,mp_pointer_count; lia).
  pose proof (Hcells (nslots-1) ltac:(lia)) as HP.
  destruct (mp_ptr_data_pop PT (table+8*(nslots-1)) HP) as [Hforward Hback].
  assert (Hbound : mp_ptr_data PT |-- “ K <= 2305843009213693951 ”).
  { sep_apply Hforward.
    prop_apply (valid_store_ptr (table+8*(nslots-1)) (mp_ptr_get PT (table+8*(nslots-1)))).
    Intros.
    match goal with Hvalid : isvalidptr _ /\ valid_ptr_value _ |- _ =>
      destruct Hvalid as [Haddr Hvalue] end.
    unfold isvalidptr in Haddr.
    change ptr_size_Z with 8 in Haddr.
    change addr_max_unsigned with 18446744073709551615 in Haddr.
    destruct Haddr as [Hlow [Hend Halign]].
    assert (HKbound : K <= 2305843009213693951) by lia.
    unfold derivable1, coq_prop. intros m Hheap. exact HKbound. }
  unfold derivable1, andp. intros m Hmem. split.
  - apply Hbound; exact Hmem.
  - exact Hmem.
Qed.

Print Assumptions mp_pointer_table_bounds_K.
