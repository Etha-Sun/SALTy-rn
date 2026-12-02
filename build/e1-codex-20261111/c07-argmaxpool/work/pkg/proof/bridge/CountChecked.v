From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From CountProof Require Import CountRepair unsigned_counters_goal.
Import Snaive_C_Rules64.
Open Scope Z_scope.
Local Open Scope sac.
Lemma checked_next9_safety_wit_1 : next9_safety_wit_1.
Proof. unfold next9_safety_wit_1; intros; entailer!. Qed.
Lemma checked_next9_safety_wit_2 : next9_safety_wit_2.
Proof. unfold next9_safety_wit_2; intros; entailer!. Qed.
Lemma checked_next9_safety_wit_3 : next9_safety_wit_3.
Proof. unfold next9_safety_wit_3; intros; entailer!. Qed.
Lemma checked_next9_return_wit_1 : next9_return_wit_1.
Proof. left; intros; rewrite next9_keeps_the_positive_remainder by lia; entailer!. Qed.
Lemma checked_next9_return_wit_2 : next9_return_wit_2.
Proof.
  left; intros; unfold count_next9.
  assert (9 <? k_pre = false) as E by (apply Z.ltb_ge; lia).
  rewrite E; entailer!.
Qed.
Lemma checked_remaining_safety_wit_1 : remaining_safety_wit_1.
Proof. unfold remaining_safety_wit_1; intros; entailer!. Qed.
Lemma checked_remaining_return_wit_1 : remaining_return_wit_1.
Proof. left; intros; unfold count_remaining; entailer!. Qed.
Lemma checked_unroll2_safety_wit_1 : unroll2_safety_wit_1.
Proof. unfold unroll2_safety_wit_1; intros; entailer!. Qed.
Lemma checked_unroll2_return_wit_1 : unroll2_return_wit_1.
Proof. unfold unroll2_return_wit_1; intros; entailer!. Qed.
Module Checked : unsigned_counters_goal.VC_Correct.
  Definition proof_of_next9_safety_wit_1 := checked_next9_safety_wit_1.
  Definition proof_of_next9_safety_wit_2 := checked_next9_safety_wit_2.
  Definition proof_of_next9_safety_wit_3 := checked_next9_safety_wit_3.
  Definition proof_of_next9_return_wit_1 := checked_next9_return_wit_1.
  Definition proof_of_next9_return_wit_2 := checked_next9_return_wit_2.
  Definition proof_of_remaining_safety_wit_1 := checked_remaining_safety_wit_1.
  Definition proof_of_remaining_return_wit_1 := checked_remaining_return_wit_1.
  Definition proof_of_unroll2_safety_wit_1 := checked_unroll2_safety_wit_1.
  Definition proof_of_unroll2_return_wit_1 := checked_unroll2_return_wit_1.
End Checked.
