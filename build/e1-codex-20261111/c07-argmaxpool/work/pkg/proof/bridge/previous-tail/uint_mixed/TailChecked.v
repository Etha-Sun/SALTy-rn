From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Import NeonStructs MixedWindows.
From neon_array Require Import neon_array_strategy_proof.
From PreviousTail Require Import uint_mixed_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- forall _, _ => intro; vc_intros end.
Lemma checked_uint_mixed_return_wit_1 : uint_mixed_return_wit_1.
Proof. unfold uint_mixed_return_wit_1; vc_intros; csimpl; apply uint_prefix_restore4. Qed.
Lemma checked_uint_mixed_partial_solve_wit_1_pure : uint_mixed_partial_solve_wit_1_pure.
Proof. unfold uint_mixed_partial_solve_wit_1_pure; vc_intros; entailer!. Qed.
Lemma checked_uint_mixed_partial_solve_wit_1 : uint_mixed_partial_solve_wit_1.
Proof. intros H; unfold uint_mixed_partial_solve_wit_1_aux; intros p_pre X; vc_intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t; csimpl; change (sizeof(UINT)) with 4; replace (p_pre+1*4) with (p_pre+4) by lia; sep_apply (uint_prefix_join4 p_pre X); entailer!. Qed.
Module Checked : uint_mixed_goal.VC_Correct.
Include neon_array_strategy_proof.
Definition proof_of_uint_mixed_return_wit_1 := checked_uint_mixed_return_wit_1.
Definition proof_of_uint_mixed_partial_solve_wit_1_pure := checked_uint_mixed_partial_solve_wit_1_pure.
Definition proof_of_uint_mixed_partial_solve_wit_1 := checked_uint_mixed_partial_solve_wit_1.
End Checked.
