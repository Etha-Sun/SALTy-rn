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
From C03GemmFunctionalSnapshot Require Import unit_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.KernelSpec C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Local Open Scope sac.


From C03GemmFunctionalSnapshot Require Import Layouts.
From C03FastFrame Require Import FastFrame.
From C03FastInt Require Import IntegerNormalization.
Require Import OutputAny.

Ltac alias_small := lazymatch goal with |- row_alias ?mr ?r < 4 =>
 eapply Z.le_lt_trans;[apply row_alias_le_row|lia] end.
Ltac progress_checked := try unfold progress_at;
 first[apply Z.le_refl |apply advance_hit
 |eapply Z.le_trans;[|apply advance_lower];progress_checked].
Ltac output_open_checked :=
 apply _derivable1_andp_intros;
 [unfold derivable1,coq_prop;intros;progress_checked
 |lazymatch goal with |- _ |-- FloatArray.undef_full ?addr ?width **
  out_frame ?mr ?c ?cm ?n ?k ?A ?W ?lo ?hi ?P ?i ?off ?width =>
  replace addr with (c+i*cm+4*off) by ring;
  apply out_state_open_any;[alias_small|split;assumption|assumption|lia|assumption] end].
Ltac output_close_checked := unfold progress_at,row_data in *;
 lazymatch goal with |- FloatArray.full ?addr ?width ?Y **
 out_frame ?mr ?c ?cm ?n ?k ?A ?W ?lo ?hi ?P ?i ?off ?width |-- _ =>
 replace addr with (c+i*cm+4*off) by ring;
 apply out_state_close_any;
 [alias_small|split;assumption|split;assumption|lia|assumption
 |first[apply (store4_window n);assumption|apply (store2_window n);assumption|apply (store1_window n);assumption]] end.
Lemma proof_of_test_neon_which_implies_wit_39:test_neon_which_implies_wit_39.
Proof.
 unfold test_neon_which_implies_wit_39.
 right;intros;subst;repeat rewrite sizeof_float in *.
 output_close_checked.
Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_which_implies_wit_39.
