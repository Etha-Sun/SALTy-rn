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
Require Import C04Join.JoinModel.
Local Open Scope sac.

Require Import C04HelperGoal.unit_goal.
Module Complete <: C04HelperGoal.unit_goal.VC_Correct.
Lemma proof_of_doz_safety_wit_1 : doz_safety_wit_1.
Proof.
unfold doz_safety_wit_1.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_doz_return_wit_1 : doz_return_wit_1.
Proof.
unfold doz_return_wit_1.
try left;intros;subst.
unfold c_doz,c_round_down;cbn.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_doz_return_wit_2 : doz_return_wit_2.
Proof.
unfold doz_return_wit_2.
try left;intros;subst.
unfold c_doz,c_round_down;cbn.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_is_po2_safety_wit_1 : is_po2_safety_wit_1.
Proof.
unfold is_po2_safety_wit_1.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_is_po2_safety_wit_2 : is_po2_safety_wit_2.
Proof.
unfold is_po2_safety_wit_2.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_is_po2_safety_wit_3 : is_po2_safety_wit_3.
Proof.
unfold is_po2_safety_wit_3.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_is_po2_safety_wit_4 : is_po2_safety_wit_4.
Proof.
unfold is_po2_safety_wit_4.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_is_po2_safety_wit_5 : is_po2_safety_wit_5.
Proof.
unfold is_po2_safety_wit_5.
try left;intros;subst.
change (0<>0) in PreH1;contradiction.
Qed.
Lemma proof_of_is_po2_return_wit_1 : is_po2_return_wit_1.
Proof.
unfold is_po2_return_wit_1.
try left;intros;subst.
unfold c_doz,c_round_down;cbn.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_round_down_po2_return_wit_1 : round_down_po2_return_wit_1.
Proof.
unfold round_down_po2_return_wit_1.
try left;intros;subst.
unfold c_doz,c_round_down;cbn.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_round_down_po2_partial_solve_wit_1_pure : round_down_po2_partial_solve_wit_1_pure.
Proof.
unfold round_down_po2_partial_solve_wit_1_pure.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_round_down_po2_partial_solve_wit_1 : round_down_po2_partial_solve_wit_1.
Proof.
unfold round_down_po2_partial_solve_wit_1.
intros _;unfold round_down_po2_partial_solve_wit_1_aux.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_round_down_po2_partial_solve_wit_2_pure : round_down_po2_partial_solve_wit_2_pure.
Proof.
unfold round_down_po2_partial_solve_wit_2_pure.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
Lemma proof_of_round_down_po2_partial_solve_wit_2 : round_down_po2_partial_solve_wit_2.
Proof.
unfold round_down_po2_partial_solve_wit_2.
intros _;unfold round_down_po2_partial_solve_wit_2_aux.
try left;intros;subst.
entailer!;repeat first[rewrite Z.max_l by lia|rewrite Z.max_r by lia];lia.
Qed.
End Complete.
Definition all_helper_fields := (Complete.proof_of_doz_safety_wit_1,Complete.proof_of_doz_return_wit_1,Complete.proof_of_doz_return_wit_2,Complete.proof_of_is_po2_safety_wit_1,Complete.proof_of_is_po2_safety_wit_2,Complete.proof_of_is_po2_safety_wit_3,Complete.proof_of_is_po2_safety_wit_4,Complete.proof_of_is_po2_safety_wit_5,Complete.proof_of_is_po2_return_wit_1,Complete.proof_of_round_down_po2_return_wit_1,Complete.proof_of_round_down_po2_partial_solve_wit_1_pure,Complete.proof_of_round_down_po2_partial_solve_wit_1,Complete.proof_of_round_down_po2_partial_solve_wit_2_pure,Complete.proof_of_round_down_po2_partial_solve_wit_2).
Print Assumptions all_helper_fields.
