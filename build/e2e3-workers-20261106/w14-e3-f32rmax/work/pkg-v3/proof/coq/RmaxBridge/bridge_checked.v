Require Import Coq.ZArith.ZArith Coq.micromega.Psatz Coq.Lists.List.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import VektoSpec.Observation.
From RmaxF32 Require Import LaneBase Core.
From RvvLib Require Import RvvLanes.
From RmaxBridge Require Import bridge_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac kz := try (match goal with Ah : list fp32 |- _ => pose proof (Zlength_nonneg Ah); lia end).

Module Checked : VC_Correct.
Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; left; intros.
  Exists (rmax_values Init (Z.shiftr batch_pre 2) X) (rmax_values Init (Z.shiftr batch_pre 2) X). entailer!.
  apply same_bits_refl.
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
  all: try (apply same_bits_refl).
  all: kz.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3, equivalent_partial_solve_wit_3_aux; intros _; intros; entailer!.
  all: try (apply same_bits_refl).
  all: kz.
Qed.
End Checked.
Print Assumptions Checked.proof_of_equivalent_safety_wit_1.
Print Assumptions Checked.proof_of_equivalent_return_wit_1.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_3.
