Require Import Coq.ZArith.ZArith Coq.micromega.Psatz Coq.Lists.List.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From VcvtLanes Require Import LaneBase NeonLanes AvxLanes CvtEquiv CharRange.
Require Import VektoSpec.Observation.
From VcvtSpec Require Import spec_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac kor :=
  match goal with
  | Hr : forall i, 0 <= i < ?m -> -128 <= Znth i ?X 0 /\ Znth i ?X 0 <= 127,
    Hn : cvt_neon_rel ?zp ?sc (sublist 0 ?b ?X) ?L, Ha : cvt_avx_rel ?zp ?sc (sublist 0 ?b ?X) ?R |- outputs_related ?L ?R =>
      eapply (outputs_related_rel zp sc (sublist 0 b X) L R);
      [ lia
      | intros i Hi; rewrite Zlength_sublist0 in Hi by lia; rewrite Znth_sublist0 by lia; apply Hr; lia
      | exact Hn | exact Ha ]
  end.

Ltac kmod := try (simpl; apply Z.rem_1_r).


Module Checked : VC_Correct.
Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; left; intros.
  Exists L_2 L_3.
  prop_apply (char_full_range input_pre (batch_pre + 7) X). Intros_p Hr.
  entailer!. kor.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof.
  unfold equivalent_partial_solve_wit_1_pure; right; intros; entailer!. all: kmod.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof.
  unfold equivalent_partial_solve_wit_1, equivalent_partial_solve_wit_1_aux; intros _; intros; entailer!. all: kmod. all: try (unfold INT64_MAX; simpl; lia).
Qed.
Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof.
  unfold equivalent_partial_solve_wit_2_pure; right; intros; entailer!. all: kmod.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof.
  unfold equivalent_partial_solve_wit_2, equivalent_partial_solve_wit_2_aux; intros _; intros; entailer!. all: kmod. all: try (unfold INT64_MAX; simpl; lia).
Qed.
Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof.
  unfold equivalent_partial_solve_wit_3_pure; right; intros.
  prop_apply (char_full_range input_pre (batch_pre + 7) X). Intros_p Hr.
  entailer!. kor.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3, equivalent_partial_solve_wit_3_aux; intros _; intros.
  prop_apply (char_full_range input_pre (batch_pre + 7) X). Intros_p Hr.
  entailer!. all: try kor. all: unfold INT64_MAX; simpl; lia.
Qed.
End Checked.
Print Assumptions Checked.proof_of_equivalent_return_wit_1.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_3.
