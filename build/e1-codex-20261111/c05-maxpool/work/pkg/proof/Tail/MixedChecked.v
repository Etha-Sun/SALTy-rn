From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From OutputTail Require Import Model MixedViews mixed_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac resource_step := unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t;
  rewrite ?FloatArray.undef_full_empty; entailer!; csimpl; entailer!.
Ltac pure_step := unfold derivable1, andp, coq_prop; intros; repeat split;
  try change INT_MAX with (2147483647:Z) in *;
  try change INT_MIN with (-2147483648:Z) in *; lia.
(* Fully applied view lemmas: W13 fsep_apply core, omitting its costly
   evar-instantiation pass. All arguments/premises are supplied below. *)
Ltac fast_view H :=
 let h := fresh "Hview" in pose proof H as h; set_String_name;
 lazymatch type of h with ?P |-- ?Q =>
 let L := (sepconlistasrts P) in sep_apply_L L h; clear h end;
 sepcon_assoc_change; subst_all_strings.
Module MixedChecked : mixed_goal.VC_Correct.
Include neon_array_strategy_proof.
Lemma proof_of_output_mixed_contract_safety_wit_1 : output_mixed_contract_safety_wit_1.
Proof. unfold output_mixed_contract_safety_wit_1; intros; pure_step. Qed.
Lemma proof_of_output_mixed_contract_entail_wit_1 : output_mixed_contract_entail_wit_1.
Proof. unfold output_mixed_contract_entail_wit_1; left; intros; fast_view (FloatArray.mixed_full_to_full in_pre 4 X); csimpl; change (2-1) with 1; try change (1 * sizeof(FLOAT)) with 4; try change (2 * sizeof(FLOAT)) with 8; try change (3 * sizeof(FLOAT)) with 12; fast_view (c05_gap_join out_pre (n_vst1_lane_f32 (n_vget_low_f32 R) 0) P); Intros; Exists (n_vget_low_f32 R) R (n_vst1_lane_f32 (n_vget_low_f32 R) 0); resource_step. Qed.
Lemma proof_of_output_mixed_contract_return_wit_1 : output_mixed_contract_return_wit_1.
Proof. unfold output_mixed_contract_return_wit_1; left; intros; fast_view (c05_gap_split out_pre A P PreH2 PreH3); Exists A; resource_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_1_pure : output_mixed_contract_partial_solve_wit_1_pure.
Proof. unfold output_mixed_contract_partial_solve_wit_1_pure; intros; pure_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_1 : output_mixed_contract_partial_solve_wit_1.
Proof.
 unfold output_mixed_contract_partial_solve_wit_1.
 intros _.
 unfold output_mixed_contract_partial_solve_wit_1_aux.
 intros.
 fast_view (FloatArray.full_to_mixed_full in_pre 4 X).
 fold (some_all X).
 unfold UndefStructPredfloat32x4_t, UndefStructPredfloat32x2_t.
 entailer!.
 all: csimpl; entailer!.
Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_2 : output_mixed_contract_partial_solve_wit_2.
Proof. unfold output_mixed_contract_partial_solve_wit_2; intros; resource_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_3_pure : output_mixed_contract_partial_solve_wit_3_pure.
Proof. unfold output_mixed_contract_partial_solve_wit_3_pure; intros; pure_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_3 : output_mixed_contract_partial_solve_wit_3.
Proof. unfold output_mixed_contract_partial_solve_wit_3; intros _; unfold output_mixed_contract_partial_solve_wit_3_aux; intros; resource_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_4_pure : output_mixed_contract_partial_solve_wit_4_pure.
Proof. unfold output_mixed_contract_partial_solve_wit_4_pure; intros; pure_step. Qed.
Lemma proof_of_output_mixed_contract_partial_solve_wit_4 : output_mixed_contract_partial_solve_wit_4.
Proof. unfold output_mixed_contract_partial_solve_wit_4; intros _; unfold output_mixed_contract_partial_solve_wit_4_aux; intros; resource_step. Qed.
End MixedChecked.
Print Assumptions MixedChecked.neon_array_strategy1_correctness.
Print Assumptions MixedChecked.neon_array_strategy2_correctness.
Print Assumptions MixedChecked.neon_array_strategy3_correctness.
Print Assumptions MixedChecked.neon_array_strategy4_correctness.
Print Assumptions MixedChecked.neon_array_strategy5_correctness.
Print Assumptions MixedChecked.neon_array_strategy6_correctness.
Print Assumptions MixedChecked.neon_array_strategy7_correctness.
Print Assumptions MixedChecked.neon_array_strategy8_correctness.
Print Assumptions MixedChecked.neon_array_strategy9_correctness.
Print Assumptions MixedChecked.neon_array_strategy10_correctness.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_safety_wit_1.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_entail_wit_1.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_return_wit_1.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_1_pure.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_1.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_2.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_3_pure.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_3.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_4_pure.
Print Assumptions MixedChecked.proof_of_output_mixed_contract_partial_solve_wit_4.
