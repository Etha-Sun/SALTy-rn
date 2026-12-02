Require Import Coq.ZArith.ZArith Coq.micromega.Psatz Coq.Lists.List.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From SigLanes Require Import SigmSpec.
Require Import VektoSpec.Observation.
From VsigSpec Require Import spec_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma outputs_related_of_eq : forall l1 l2, l1 = l2 -> outputs_related l1 l2.
Proof.
  intros l1 l2 H. subst l2. unfold outputs_related. induction l1; constructor; [apply same_bits_refl | assumption].
Qed.

Ltac kz := try (match goal with Ah : list fp32 |- _ => pose proof (Zlength_nonneg Ah); lia end).
Ltac ksh := try (repeat rewrite Z.shiftr_div_pow2 in * by lia; change (2 ^ 2) with 4 in *;
                 Z.to_euclidean_division_equations; lia).
Ltac kor := rewrite sigm_avx_eq_rvv; apply outputs_related_of_eq; reflexivity.

Module Checked : VC_Correct.
Include VsigRvv.vsig_array_strategy_proof.
Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_equivalent_safety_wit_2 : equivalent_safety_wit_2.
Proof. unfold equivalent_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_equivalent_safety_wit_3 : equivalent_safety_wit_3.
Proof. unfold equivalent_safety_wit_3; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; left; intros.
  Exists (sigm_avx X) (sigm_rvv X). entailer!. kor.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure; intros; entailer!. Qed.
Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof. unfold equivalent_partial_solve_wit_1, equivalent_partial_solve_wit_1_aux; intros _; intros; entailer!. Qed.
Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof. unfold equivalent_partial_solve_wit_2_pure; intros; entailer!. Qed.
Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof. unfold equivalent_partial_solve_wit_2, equivalent_partial_solve_wit_2_aux; intros _; intros; entailer!. all: kz. Qed.
Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof.
  unfold equivalent_partial_solve_wit_3_pure; right; intros; entailer!.
  all: try kor.
  all: kz. all: ksh.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3, equivalent_partial_solve_wit_3_aux; intros _; intros; entailer!.
  all: try kor.
  all: kz. all: ksh.
Qed.
End Checked.
Print Assumptions Checked.proof_of_equivalent_safety_wit_1.
Print Assumptions Checked.proof_of_equivalent_return_wit_1.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_3.
