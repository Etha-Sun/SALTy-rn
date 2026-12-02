From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Import NeonStructs MixedWindows.
From neon_array Require Import neon_array_strategy_proof.
From PreviousTail Require Import float_mixed_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- forall _, _ => intro; vc_intros end.
Lemma checked_float_mixed_return_wit_1 : float_mixed_return_wit_1.
Proof. unfold float_mixed_return_wit_1; vc_intros; csimpl; apply float_prefix_restore4. Qed.
Lemma checked_float_mixed_partial_solve_wit_1_pure : float_mixed_partial_solve_wit_1_pure.
Proof. unfold float_mixed_partial_solve_wit_1_pure; vc_intros; entailer!. Qed.
Lemma checked_float_mixed_partial_solve_wit_1 : float_mixed_partial_solve_wit_1.
Proof. intros H; unfold float_mixed_partial_solve_wit_1_aux; intros p_pre X; vc_intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t; csimpl; change (sizeof(FLOAT)) with 4; replace (p_pre+1*4) with (p_pre+4) by lia; sep_apply (float_prefix_join4 p_pre X); entailer!. Qed.
Module Checked : float_mixed_goal.VC_Correct.
Include neon_array_strategy_proof.
Definition proof_of_float_mixed_return_wit_1 := checked_float_mixed_return_wit_1.
Definition proof_of_float_mixed_partial_solve_wit_1_pure := checked_float_mixed_partial_solve_wit_1_pure.
Definition proof_of_float_mixed_partial_solve_wit_1 := checked_float_mixed_partial_solve_wit_1.
End Checked.
