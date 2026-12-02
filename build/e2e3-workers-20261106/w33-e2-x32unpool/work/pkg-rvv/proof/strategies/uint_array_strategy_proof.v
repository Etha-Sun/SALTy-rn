Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From UnStrat Require Import uint_array_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import UnpoolSpec.UnpoolSpec.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedUIntArray : uint_array_Strategy_Correct.

Lemma uint_array_strategy7_correctness : uint_array_strategy7.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma uint_array_strategy8_correctness : uint_array_strategy8.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma uint_array_strategy9_correctness : uint_array_strategy9.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma uint_array_strategy12_correctness : uint_array_strategy12.
Proof.
  pre_process_default.
  subst n.
  rewrite UIntArray.undef_full_empty.
  cancel.
Qed.

Lemma uint_array_strategy13_correctness : uint_array_strategy13.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite UIntArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma uint_array_strategy10_correctness : uint_array_strategy10.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UIntArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma uint_array_strategy11_correctness : uint_array_strategy11.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (UIntArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma uint_array_strategy14_correctness : uint_array_strategy14.
Proof.
  pre_process_default.
  subst q n2.
  cancel.
Qed.

End CheckedUIntArray.
Include CheckedUIntArray.
Print Assumptions CheckedUIntArray.uint_array_strategy10_correctness.
