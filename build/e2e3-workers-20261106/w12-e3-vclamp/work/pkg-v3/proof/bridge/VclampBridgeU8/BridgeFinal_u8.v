Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From VclampBridgeU8 Require Import bridge_u8_goal.
From VclampBridgeU8 Require Import bytes_u8_strategy_goal bytes_u8_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VektoSpec.Observation.
Require Import VclampSpec.BridgeSpec.
Local Open Scope sac.

Lemma proof_of_compare_outputs_u8_safety_wit_1 : compare_outputs_u8_safety_wit_1.
Proof.
unfold compare_outputs_u8_safety_wit_1; intros.
entailer!.
Qed.

Lemma proof_of_compare_outputs_u8_safety_wit_2 : compare_outputs_u8_safety_wit_2.
Proof.
unfold compare_outputs_u8_safety_wit_2; intros.
entailer!.
Qed.

Lemma proof_of_compare_outputs_u8_safety_wit_3 : compare_outputs_u8_safety_wit_3.
Proof.
unfold compare_outputs_u8_safety_wit_3; intros.
entailer!.
Qed.

Lemma proof_of_compare_outputs_u8_safety_wit_4 : compare_outputs_u8_safety_wit_4.
Proof.
unfold compare_outputs_u8_safety_wit_4; intros.
entailer!.
Qed.

Lemma proof_of_compare_outputs_u8_entail_wit_1 : compare_outputs_u8_entail_wit_1.
Proof.
unfold compare_outputs_u8_entail_wit_1; left; intros.
entailer!.
all: try (unfold sublist; simpl; reflexivity).
Qed.

Lemma proof_of_compare_outputs_u8_entail_wit_2 : compare_outputs_u8_entail_wit_2.
Proof.
unfold compare_outputs_u8_entail_wit_2; left; intros.
entailer!.
all: try lia.
all: try (apply sublist_succ_eq; [lia|lia|lia|assumption|assumption]).
Qed.

Lemma proof_of_compare_outputs_u8_return_wit_1 : compare_outputs_u8_return_wit_1.
Proof.
unfold compare_outputs_u8_return_wit_1; left; intros.
assert (Hi : i = n_pre) by lia. subst i.
entailer!.
all: try (symmetry; eapply cmp_full with (i := n_pre); [lia|lia|lia|assumption]).
Qed.

Lemma proof_of_compare_outputs_u8_return_wit_2 : compare_outputs_u8_return_wit_2.
Proof.
unfold compare_outputs_u8_return_wit_2; left; intros.
entailer!.
all: try (symmetry; eapply cmp_diff; eassumption).
Qed.

Lemma proof_of_compare_outputs_u8_partial_solve_wit_1 : compare_outputs_u8_partial_solve_wit_1.
Proof.
unfold compare_outputs_u8_partial_solve_wit_1; intros.
entailer!.
all: try (match goal with |- UCharArray.full ?p ?m ?l |-- _ ** UCharArray.missing_i _ ?i _ _ _ => sep_apply (UCharArray.full_split_to_missing_i p i m l 0) end).
all: try lia.
all: try entailer!.
Qed.

Lemma proof_of_compare_outputs_u8_partial_solve_wit_2 : compare_outputs_u8_partial_solve_wit_2.
Proof.
unfold compare_outputs_u8_partial_solve_wit_2; intros.
entailer!.
all: try (match goal with |- UCharArray.full ?p ?m ?l |-- _ ** UCharArray.missing_i _ ?i _ _ _ => sep_apply (UCharArray.full_split_to_missing_i p i m l 0) end).
all: try lia.
all: try entailer!.
Qed.

Lemma proof_of_cex_u8_return_wit_1 : cex_u8_return_wit_1.
Proof.
unfold cex_u8_return_wit_1; left; intros.
subst batch_pre. subst retval.
Exists (a_out lo hi 1 L0 1) (b8u_out lo hi 1 L0 1).
entailer!.
all: try (apply a_ne_b8u_full; lia).
all: try (apply cmp_ret_ne; apply a_ne_b8u_full; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_1_pure : cex_u8_partial_solve_wit_1_pure.
Proof.
unfold cex_u8_partial_solve_wit_1_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_1 : cex_u8_partial_solve_wit_1.
Proof.
unfold cex_u8_partial_solve_wit_1, cex_u8_partial_solve_wit_1_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_2_pure : cex_u8_partial_solve_wit_2_pure.
Proof.
unfold cex_u8_partial_solve_wit_2_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_2 : cex_u8_partial_solve_wit_2.
Proof.
unfold cex_u8_partial_solve_wit_2, cex_u8_partial_solve_wit_2_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_3_pure : cex_u8_partial_solve_wit_3_pure.
Proof.
unfold cex_u8_partial_solve_wit_3_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_cex_u8_partial_solve_wit_3 : cex_u8_partial_solve_wit_3.
Proof.
unfold cex_u8_partial_solve_wit_3, cex_u8_partial_solve_wit_3_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_return_wit_1 : equivalent_u8_return_wit_1.
Proof.
unfold equivalent_u8_return_wit_1; left; intros.
subst retval.
Exists (a_out lo hi batch_pre L0 batch_pre) (b8u_out lo hi batch_pre L0 batch_pre).
entailer!.
all: try (unfold outputs_related; apply a_out_eq_b8u; lia).
all: try (apply cmp_ret_eq; apply a_out_eq_b8u; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_1_pure : equivalent_u8_partial_solve_wit_1_pure.
Proof.
unfold equivalent_u8_partial_solve_wit_1_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_1 : equivalent_u8_partial_solve_wit_1.
Proof.
unfold equivalent_u8_partial_solve_wit_1, equivalent_u8_partial_solve_wit_1_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_2_pure : equivalent_u8_partial_solve_wit_2_pure.
Proof.
unfold equivalent_u8_partial_solve_wit_2_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_2 : equivalent_u8_partial_solve_wit_2.
Proof.
unfold equivalent_u8_partial_solve_wit_2, equivalent_u8_partial_solve_wit_2_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_3_pure : equivalent_u8_partial_solve_wit_3_pure.
Proof.
unfold equivalent_u8_partial_solve_wit_3_pure; try left; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Lemma proof_of_equivalent_u8_partial_solve_wit_3 : equivalent_u8_partial_solve_wit_3.
Proof.
unfold equivalent_u8_partial_solve_wit_3, equivalent_u8_partial_solve_wit_3_aux; intros _; intros.
entailer!.
all: try (unfold INT64_MAX in *; lia).
all: try (unfold a_out, b8u_out; rewrite Zlength_vgen; lia).
Qed.

Module Checked : VC_Correct.
Definition bytes_u8_strategy12_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy12_correctness.
Definition bytes_u8_strategy13_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy13_correctness.
Definition bytes_u8_strategy14_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy14_correctness.
Definition bytes_u8_strategy15_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy15_correctness.
Definition bytes_u8_strategy1_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy1_correctness.
Definition bytes_u8_strategy3_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy3_correctness.
Definition bytes_u8_strategy4_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy4_correctness.
Definition bytes_u8_strategy6_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy6_correctness.
Definition bytes_u8_strategy10_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy10_correctness.
Definition bytes_u8_strategy2_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy2_correctness.
Definition bytes_u8_strategy5_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy5_correctness.
Definition bytes_u8_strategy9_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy9_correctness.
Definition bytes_u8_strategy7_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy7_correctness.
Definition bytes_u8_strategy8_correctness := VclampBridgeU8.bytes_u8_strategy_proof.bytes_u8_strategy8_correctness.
Definition proof_of_compare_outputs_u8_safety_wit_1 := proof_of_compare_outputs_u8_safety_wit_1.
Definition proof_of_compare_outputs_u8_safety_wit_2 := proof_of_compare_outputs_u8_safety_wit_2.
Definition proof_of_compare_outputs_u8_safety_wit_3 := proof_of_compare_outputs_u8_safety_wit_3.
Definition proof_of_compare_outputs_u8_safety_wit_4 := proof_of_compare_outputs_u8_safety_wit_4.
Definition proof_of_compare_outputs_u8_entail_wit_1 := proof_of_compare_outputs_u8_entail_wit_1.
Definition proof_of_compare_outputs_u8_entail_wit_2 := proof_of_compare_outputs_u8_entail_wit_2.
Definition proof_of_compare_outputs_u8_return_wit_1 := proof_of_compare_outputs_u8_return_wit_1.
Definition proof_of_compare_outputs_u8_return_wit_2 := proof_of_compare_outputs_u8_return_wit_2.
Definition proof_of_compare_outputs_u8_partial_solve_wit_1 := proof_of_compare_outputs_u8_partial_solve_wit_1.
Definition proof_of_compare_outputs_u8_partial_solve_wit_2 := proof_of_compare_outputs_u8_partial_solve_wit_2.
Definition proof_of_cex_u8_return_wit_1 := proof_of_cex_u8_return_wit_1.
Definition proof_of_cex_u8_partial_solve_wit_1_pure := proof_of_cex_u8_partial_solve_wit_1_pure.
Definition proof_of_cex_u8_partial_solve_wit_1 := proof_of_cex_u8_partial_solve_wit_1.
Definition proof_of_cex_u8_partial_solve_wit_2_pure := proof_of_cex_u8_partial_solve_wit_2_pure.
Definition proof_of_cex_u8_partial_solve_wit_2 := proof_of_cex_u8_partial_solve_wit_2.
Definition proof_of_cex_u8_partial_solve_wit_3_pure := proof_of_cex_u8_partial_solve_wit_3_pure.
Definition proof_of_cex_u8_partial_solve_wit_3 := proof_of_cex_u8_partial_solve_wit_3.
Definition proof_of_equivalent_u8_return_wit_1 := proof_of_equivalent_u8_return_wit_1.
Definition proof_of_equivalent_u8_partial_solve_wit_1_pure := proof_of_equivalent_u8_partial_solve_wit_1_pure.
Definition proof_of_equivalent_u8_partial_solve_wit_1 := proof_of_equivalent_u8_partial_solve_wit_1.
Definition proof_of_equivalent_u8_partial_solve_wit_2_pure := proof_of_equivalent_u8_partial_solve_wit_2_pure.
Definition proof_of_equivalent_u8_partial_solve_wit_2 := proof_of_equivalent_u8_partial_solve_wit_2.
Definition proof_of_equivalent_u8_partial_solve_wit_3_pure := proof_of_equivalent_u8_partial_solve_wit_3_pure.
Definition proof_of_equivalent_u8_partial_solve_wit_3 := proof_of_equivalent_u8_partial_solve_wit_3.
End Checked.
Print Assumptions Checked.proof_of_compare_outputs_u8_safety_wit_1.
Print Assumptions Checked.proof_of_compare_outputs_u8_safety_wit_2.
Print Assumptions Checked.proof_of_compare_outputs_u8_safety_wit_3.
Print Assumptions Checked.proof_of_compare_outputs_u8_safety_wit_4.
Print Assumptions Checked.proof_of_compare_outputs_u8_entail_wit_1.
Print Assumptions Checked.proof_of_compare_outputs_u8_entail_wit_2.
Print Assumptions Checked.proof_of_compare_outputs_u8_return_wit_1.
Print Assumptions Checked.proof_of_compare_outputs_u8_return_wit_2.
Print Assumptions Checked.proof_of_compare_outputs_u8_partial_solve_wit_1.
Print Assumptions Checked.proof_of_compare_outputs_u8_partial_solve_wit_2.
Print Assumptions Checked.proof_of_cex_u8_return_wit_1.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_1_pure.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_1.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_2_pure.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_2.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_3_pure.
Print Assumptions Checked.proof_of_cex_u8_partial_solve_wit_3.
Print Assumptions Checked.proof_of_equivalent_u8_return_wit_1.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_1_pure.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_1.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_2_pure.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_2.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_3_pure.
Print Assumptions Checked.proof_of_equivalent_u8_partial_solve_wit_3.
Print Assumptions Checked.bytes_u8_strategy12_correctness.
Print Assumptions Checked.bytes_u8_strategy13_correctness.
Print Assumptions Checked.bytes_u8_strategy14_correctness.
Print Assumptions Checked.bytes_u8_strategy15_correctness.
Print Assumptions Checked.bytes_u8_strategy1_correctness.
Print Assumptions Checked.bytes_u8_strategy3_correctness.
Print Assumptions Checked.bytes_u8_strategy4_correctness.
Print Assumptions Checked.bytes_u8_strategy6_correctness.
Print Assumptions Checked.bytes_u8_strategy10_correctness.
Print Assumptions Checked.bytes_u8_strategy2_correctness.
Print Assumptions Checked.bytes_u8_strategy5_correctness.
Print Assumptions Checked.bytes_u8_strategy9_correctness.
Print Assumptions Checked.bytes_u8_strategy7_correctness.
Print Assumptions Checked.bytes_u8_strategy8_correctness.
