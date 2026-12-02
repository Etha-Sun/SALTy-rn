From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From ArgmaxPool Require Import NeonStructs MixedWindows.
From neon_array Require Import neon_array_strategy_proof.
From InputHoles Require Import float_pair_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- forall _, _ => intro; vc_intros end.
Lemma checked_float_pair_safety_wit_1 : float_pair_safety_wit_1.
Proof. unfold float_pair_safety_wit_1; vc_intros; entailer!. Qed.
Lemma checked_float_pair_entail_wit_1 : float_pair_entail_wit_1.
Proof. unfold float_pair_entail_wit_1; left; vc_intros; csimpl; change (sizeof(FLOAT)) with 4; replace (p_pre+1*4) with (p_pre+4) by lia; replace (p_pre+2*4) with (p_pre+8) by lia; replace (p_pre+3*4) with (p_pre+12) by lia; prop_apply FloatArray.full_Zlength; Intros; prop_apply (FloatArray.full_Zlength (p_pre+8)); Intros; pose proof (gap_assemble p_pre X Y 3 ltac:(lia)) as Hj; unfold gap_cells in Hj; change (3+3) with 6 in Hj; sep_apply Hj; entailer!. Qed.
Lemma checked_float_pair_return_wit_1 : float_pair_return_wit_1.
Proof. unfold float_pair_return_wit_1; left; vc_intros; csimpl; change (sizeof(FLOAT)) with 4; replace (p_pre+1*4) with (p_pre+4) by lia; replace (p_pre+2*4) with (p_pre+8) by lia; replace (p_pre+3*4) with (p_pre+12) by lia; pose proof (gap_restore p_pre X Y 3 ltac:(assumption) ltac:(assumption) ltac:(lia)) as Hr; unfold gap_cells in Hr; change (3+3) with 6 in Hr; sep_apply Hr; entailer!. Qed.
Lemma checked_float_pair_partial_solve_wit_1_pure : float_pair_partial_solve_wit_1_pure.
Proof. unfold float_pair_partial_solve_wit_1_pure; vc_intros; entailer!. Qed.
Lemma checked_float_pair_partial_solve_wit_1 : float_pair_partial_solve_wit_1.
Proof. intros H; unfold float_pair_partial_solve_wit_1_aux; intros p_pre Y X; vc_intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t; csimpl; entailer!. Qed.
Lemma checked_float_pair_partial_solve_wit_2_pure : float_pair_partial_solve_wit_2_pure.
Proof. unfold float_pair_partial_solve_wit_2_pure; vc_intros; entailer!. Qed.
Lemma checked_float_pair_partial_solve_wit_2 : float_pair_partial_solve_wit_2.
Proof. intros H; unfold float_pair_partial_solve_wit_2_aux; intros p_pre Y X; vc_intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t; csimpl; entailer!. Qed.
Module Checked : float_pair_goal.VC_Correct.
Include neon_array_strategy_proof.
Definition proof_of_float_pair_safety_wit_1 := checked_float_pair_safety_wit_1.
Definition proof_of_float_pair_entail_wit_1 := checked_float_pair_entail_wit_1.
Definition proof_of_float_pair_return_wit_1 := checked_float_pair_return_wit_1.
Definition proof_of_float_pair_partial_solve_wit_1_pure := checked_float_pair_partial_solve_wit_1_pure.
Definition proof_of_float_pair_partial_solve_wit_1 := checked_float_pair_partial_solve_wit_1.
Definition proof_of_float_pair_partial_solve_wit_2_pure := checked_float_pair_partial_solve_wit_2_pure.
Definition proof_of_float_pair_partial_solve_wit_2 := checked_float_pair_partial_solve_wit_2.
End Checked.
