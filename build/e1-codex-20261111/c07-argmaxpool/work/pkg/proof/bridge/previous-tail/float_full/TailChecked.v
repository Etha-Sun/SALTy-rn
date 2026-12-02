From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Import NeonStructs MixedWindows.
From neon_array Require Import neon_array_strategy_proof.
From PreviousTail Require Import float_full_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- forall _, _ => intro; vc_intros end.
Lemma checked_float_full_return_wit_1 : float_full_return_wit_1.
Proof. unfold float_full_return_wit_1; vc_intros; unfold some_all; apply FloatArray.mixed_full_to_full. Qed.
Lemma checked_float_full_partial_solve_wit_1_pure : float_full_partial_solve_wit_1_pure.
Proof. unfold float_full_partial_solve_wit_1_pure; vc_intros; entailer!. Qed.
Lemma checked_float_full_partial_solve_wit_1 : float_full_partial_solve_wit_1.
Proof. intros H; unfold float_full_partial_solve_wit_1_aux; intros p_pre X; vc_intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t; csimpl; unfold some_all; sep_apply FloatArray.full_to_mixed_full; entailer!. Qed.
Module Checked : float_full_goal.VC_Correct.
Include neon_array_strategy_proof.
Definition proof_of_float_full_return_wit_1 := checked_float_full_return_wit_1.
Definition proof_of_float_full_partial_solve_wit_1_pure := checked_float_full_partial_solve_wit_1_pure.
Definition proof_of_float_full_partial_solve_wit_1 := checked_float_full_partial_solve_wit_1.
End Checked.
