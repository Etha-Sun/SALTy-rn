(* Proofs of the verification conditions of the spec unit (spec.c::equivalent + comparator + the two callee contracts).
   Every statement is re-checked by Coq against the freshly generated flat_goal.v (Module Checked : VC_Correct in SpecFinal.v). *)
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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import CvtLanes.RvvSpec.
Require Import CvtLanes.NeonLanes.
Require Import CvtLanes.CvtCond.
Require Import CvtLanes.NeonBridge CvtLanes.NeonArrays.
Require Import VektoSpec.observation.
Local Open Scope sac.
From CvtRvv Require Import cvt_array_strategy_goal.
From CvtRvv Require Import cvt_array_strategy_proof.
From CvtBridge Require Import flat_goal.

Definition int8_list (l : list Z) : Prop := Forall (fun x => -128 <= x <= 127) l.

Lemma char_seg_range : forall l p lo hi, CharArray.seg p lo hi l |-- “ int8_list l ”.
Proof.
  induction l; intros; unfold CharArray.seg; simpl.
  - entailer!. constructor.
  - sep_apply (store_char_range (p + lo * 1) a).
    Intros.
    pose proof (IHl p (lo + 1) hi) as HI.
    unfold CharArray.seg in HI; simpl in HI.
    sep_apply HI.
    Intros.
    entailer!.
    constructor; [ | assumption ].
    unfold Byte.min_signed, Byte.max_signed in *. simpl in *. lia.
Qed.

Lemma char_full_range : forall p n l, CharArray.full p n l |-- “ int8_list l ”.
Proof. intros. sep_apply CharArray.full_to_seg. apply char_seg_range. Qed.

Lemma shiftr2_facts : forall b, 0 <= b -> 0 <= Z.shiftr b 2 /\ Z.shiftr b 2 <= b.
Proof.
  intros b H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4.
  split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia].
Qed.

Lemma cvt_eq : forall zp sc L, -128 <= zp <= 127 -> no_nan_prod sc L -> cvt_rvv_list zp sc L = cvt_neon_list zp sc L.
Proof. intros. symmetry. apply neon_list_eq_rvv_list; assumption. Qed.

(* ---------------- comparator ---------------- *)

Lemma proof_of_compare_outputs_safety_wit_1 : compare_outputs_safety_wit_1.
Proof. unfold compare_outputs_safety_wit_1; intros. entailer!. Qed.

Lemma proof_of_compare_outputs_safety_wit_2 : compare_outputs_safety_wit_2.
Proof.
  unfold compare_outputs_safety_wit_2; intros.
  entailer!.
  match goal with H : X = Y |- _ => subst Y end.
  congruence.
Qed.

Lemma proof_of_compare_outputs_safety_wit_3 : compare_outputs_safety_wit_3.
Proof. unfold compare_outputs_safety_wit_3; intros. entailer!. Qed.

Lemma proof_of_compare_outputs_entail_wit_1 : compare_outputs_entail_wit_1.
Proof. unfold compare_outputs_entail_wit_1; intros. entailer!. Qed.

Lemma proof_of_compare_outputs_entail_wit_2 : compare_outputs_entail_wit_2.
Proof. unfold compare_outputs_entail_wit_2; intros. entailer!. Qed.

Lemma proof_of_compare_outputs_return_wit_1 : compare_outputs_return_wit_1.
Proof. unfold compare_outputs_return_wit_1; intros. entailer!. Qed.

Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof.
  unfold compare_outputs_partial_solve_wit_1; intros.
  prop_apply (char_full_range x_pre n_pre X).
  prop_apply (char_full_range y_pre n_pre Y).
  Intros.
  sep_apply (CharArray.full_split_to_missing_i x_pre i n_pre X 0).
  entailer!.
  all: try apply Z.rem_1_r.
  all: try lia.
Qed.

Lemma proof_of_compare_outputs_partial_solve_wit_2 : compare_outputs_partial_solve_wit_2.
Proof.
  unfold compare_outputs_partial_solve_wit_2; intros.
  prop_apply (char_full_range x_pre n_pre X).
  prop_apply (char_full_range y_pre n_pre Y).
  Intros.
  sep_apply (CharArray.full_split_to_missing_i y_pre i n_pre Y 0).
  entailer!.
  all: try apply Z.rem_1_r.
  all: try lia.
Qed.

(* ---------------- equivalent ---------------- *)

Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1; intros. entailer!. Qed.

Lemma proof_of_equivalent_safety_wit_2 : equivalent_safety_wit_2.
Proof. unfold equivalent_safety_wit_2; intros. entailer!. Qed.

Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; right; intros.
  entailer!.
  all: pose proof (shiftr2_facts batch_pre ltac:(lia)).
  all: first [ (unfold outputs_related; reflexivity)
             | (rewrite <- sublist_split by lia; apply sublist_self; lia) ].
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof.
  unfold equivalent_partial_solve_wit_1; intros _; unfold equivalent_partial_solve_wit_1_aux; intros.
  entailer!.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure; intros. entailer!. Qed.

Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof.
  unfold equivalent_partial_solve_wit_2_pure; right; intros.
  pose proof (shiftr2_facts batch_pre ltac:(lia)).
  entailer!.
  rewrite Zlength_sublist by lia. lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof.
  unfold equivalent_partial_solve_wit_2; intros _; unfold equivalent_partial_solve_wit_2_aux; intros.
  pose proof (shiftr2_facts batch_pre ltac:(lia)).
  sep_apply (FloatArray.full_split_to_full input_pre (Z.shiftr batch_pre 2) (Z.shiftr batch_pre 2 + 4) A).
  entailer!.
  all: try (rewrite Zlength_sublist by lia; lia).
  all: lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof.
  unfold equivalent_partial_solve_wit_3_pure; right; intros.
  pose proof (shiftr2_facts batch_pre ltac:(lia)).
  assert (Hz : Zlength (sublist 0 (Z.shiftr batch_pre 2) A) = Z.shiftr batch_pre 2) by (rewrite Zlength_sublist by lia; lia).
  entailer!.
  all: first [ (apply cvt_eq; [lia | assumption])
             | (unfold outputs_related; reflexivity)
             | (rewrite Zlength_cvt; assumption) ].
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3; intros _; unfold equivalent_partial_solve_wit_3_aux; intros.
  pose proof (shiftr2_facts batch_pre ltac:(lia)).
  rewrite (cvt_eq zp sc) by (try lia; assumption).
  entailer!.
  all: rewrite Zlength_cvt, Zlength_sublist by lia; lia.
Qed.
