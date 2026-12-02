Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From UnStrat Require Import ptr_array_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedPtrArray : ptr_array_Strategy_Correct.

Lemma ptr_array_strategy1_correctness : ptr_array_strategy1.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (PtrArray.full_split_to_full p (n - m) n l).
  - dump_pre_spatial. lia.
  - replace (n - (n - m)) with m by lia.
    assert (E : sizeof_front_end_type FET_ptr = ptr_size_Z) by (rewrite sizeof_ptr; reflexivity).
    rewrite E.
    cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma ptr_array_strategy2_correctness : ptr_array_strategy2.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  assert (E : sizeof_front_end_type FET_ptr = ptr_size_Z) by (rewrite sizeof_ptr; reflexivity).
  rewrite E.
  sep_apply_l_atomic (PtrArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma ptr_array_strategy3_correctness : ptr_array_strategy3.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite PtrArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma ptr_array_strategy4_correctness : ptr_array_strategy4.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma ptr_array_strategy5_correctness : ptr_array_strategy5.
Proof.
  pre_process_default.
  subst a.
  sep_apply_l_atomic (PtrArray.full_split_to_missing_i p 0 n l 0).
  - dump_pre_spatial. lia.
  - unfold StorePtrAsElement.storeA.
    cancel (PtrArray.missing_i p 0 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    replace (p + 0 * ptr_size_Z) with p by lia.
    cancel.
Qed.

Lemma ptr_array_strategy6_correctness : ptr_array_strategy6.
Proof.
  pre_process_default.
  subst a.
  assert (S : poly_store FET_ptr p (Znth 0 l 0) |-- StorePtrAsElement.storeA p 0 (Znth 0 l 0)).
  { unfold StorePtrAsElement.storeA. replace (p + 0 * ptr_size_Z) with p by lia. entailer!. }
  assert (M : PtrArray.missing_i p 0 0 n l ** poly_store FET_ptr p (Znth 0 l 0) |-- PtrArray.full p n (replace_Znth 0 (Znth 0 l 0) l)).
  { rewrite (logic_equiv_sepcon_comm (PtrArray.missing_i p 0 0 n l)).
    sep_apply S.
    apply (PtrArray.missing_i_merge_to_full p 0 n (Znth 0 l 0) l).
    lia. }
  rewrite replace_Znth_Znth in M.
  sep_apply M.
  cancel.
Qed.

End CheckedPtrArray.
Include CheckedPtrArray.
Print Assumptions CheckedPtrArray.ptr_array_strategy1_correctness.
