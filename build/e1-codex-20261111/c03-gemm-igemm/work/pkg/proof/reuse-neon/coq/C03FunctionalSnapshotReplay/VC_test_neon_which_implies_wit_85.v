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
Require Import PackedWhich.

Ltac packed_open_checked := lazymatch goal with |- _ |-- ?Q =>
 multimatch Q with context[packed_except ?w ?n ?k ?W ?M ?g] =>
 let HG:=fresh in assert(HG:0<=g<Z.quot(n+7)8*(k+1)) by (split;assumption);
 multimatch goal with HW : packed_wf n k W M |- _ =>
  sep_apply (packed_open_readable_C w n k W M g HG HW) end;
 unfold packed_cell;entailer! end end.
Ltac packed_close_checked := lazymatch goal with |- ?P |-- _ =>
 multimatch P with context[packed_except ?w ?n ?k ?W ?M ?g] =>
 let HG:=fresh in assert(HG:0<=g<Z.quot(n+7)8*(k+1)) by (split;assumption);
 let HC:=fresh in pose proof(packed_close_C w n k W M g HG) as HC;
 unfold packed_cell in HC;sep_apply HC;entailer! end end.
Lemma proof_of_test_neon_which_implies_wit_85:test_neon_which_implies_wit_85.
Proof.
 unfold test_neon_which_implies_wit_85.
 right;intros.
 packed_close_checked.
Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_which_implies_wit_85.
