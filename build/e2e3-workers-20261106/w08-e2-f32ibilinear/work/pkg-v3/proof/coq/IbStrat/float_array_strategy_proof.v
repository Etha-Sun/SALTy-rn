Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From IbSpec Require Import IbSpec.
From IbStrat Require Import float_array_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedFloatArray : float_array_Strategy_Correct.

Lemma float_array_strategy1_correctness : float_array_strategy1.
Proof.
  pre_process_default; subst q.
  prop_apply (FloatArray.full_Zlength p n l).
  Intros_p Hlen.
  sep_apply_l_atomic (FloatArray.full_split_to_missing_i p i n l fp32_zero).
  - dump_pre_spatial. lia.
  - unfold StoreFloatAsElement.storeA.
    cancel (FloatArray.missing_i p i 0 n l).
    Intros_r v __default_fp32.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    assert (Hi : 0 <= i < Zlength l) by (rewrite Hlen; lia).
    rewrite (Znth_indep l i fp32_zero __default_fp32 Hi).
    cancel.
Qed.

Lemma float_array_strategy2_correctness : float_array_strategy2.
Proof.
  pre_process_default; subst q j.
  unfold StoreFloatAsElement.storeA.
  sep_apply_l_atomic
    (FloatArray.missing_i_merge_to_full p i n (Znth i l __default_fp32) l).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth. cancel.
Qed.

Lemma float_array_strategy3_correctness : float_array_strategy3.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma float_array_strategy4_correctness : float_array_strategy4.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma float_array_strategy5_correctness : float_array_strategy5.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma float_array_strategy6_correctness : float_array_strategy6.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (FloatArray.full_split_to_full p (n - m) n l).
  - dump_pre_spatial. lia.
  - replace (n - (n - m)) with m by lia.
    cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma float_array_strategy7_correctness : float_array_strategy7.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (FloatArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma float_array_strategy8_correctness : float_array_strategy8.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite FloatArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

End CheckedFloatArray.
Include CheckedFloatArray.
Print Assumptions CheckedFloatArray.float_array_strategy1_correctness.
Print Assumptions CheckedFloatArray.float_array_strategy2_correctness.
