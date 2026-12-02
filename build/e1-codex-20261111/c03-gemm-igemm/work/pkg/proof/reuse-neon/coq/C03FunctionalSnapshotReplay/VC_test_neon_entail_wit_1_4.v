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
From C03ArrayForget Require Import ArrayForget.
Ltac normalize_register_addresses :=
 repeat multimatch goal with
 | |-context[RE_const (eval_addr_expr ?R) ?T] =>
   progress rewrite (eval_addr R T)
 end.


Ltac only_pure Q := lazymatch Q with
 | coq_prop _ => idtac
 | andp ?A ?B => only_pure A;only_pure B end.
Ltac pure_checked := unfold derivable1,andp,coq_prop;intros;
 repeat first[assumption|reflexivity|apply conj];lia.
Ltac cancel_checked := forget_arrays_checked;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac structural_checked := lazymatch goal with |- _ |-- ?Q => first[
 only_pure Q;pure_checked
 |repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;[pure_checked|cancel_checked]
 |cancel_checked] end.
From C03ZeroNormalize Require Import ZeroNormalize.
From C03FunctionalJoins Require Import ZeroPlus.
From C03Gemm Require Import ProbeGeometry.
From C03DetArith Require Import CArithmetic.

From C03FunctionalEntryNine Require Import EntryArithmetic.
Lemma proof_of_test_neon_entail_wit_1_4:test_neon_entail_wit_1_4.
Proof. unfold test_neon_entail_wit_1_4;right;intros;subst;unfold probe_geometry in *;repeat match goal with H : _ /\ _ |- _ => destruct H end;pose proof(entry_offset_bound BA0 SA0 4 (KC0) 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBA00;pose proof(entry_offset_bound BA0 SA0 4 (KC0) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBA01;pose proof(entry_offset_bound BA0 SA0 4 (KC0) 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBA02;pose proof(entry_offset_bound BA0 SA0 4 (KC0) 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBA03;pose proof(entry_offset_bound BC0 SC0 4 (4*N0) 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBC00;pose proof(entry_offset_bound BC0 SC0 4 (4*N0) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBC01;pose proof(entry_offset_bound BC0 SC0 4 (4*N0) 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBC02;pose proof(entry_offset_bound BC0 SC0 4 (4*N0) 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HBBC03;try rewrite (u64_small BA0) by lia;try rewrite (u64_small BC0) by lia;try rewrite (u64_small (BA0+SA0)) by lia;try rewrite (u64_small (BC0+SC0)) by lia;try rewrite (u64_small (BA0+SA0+SA0)) by lia;try rewrite (u64_small (BC0+SC0+SC0)) by lia;repeat rewrite (u64_small _) by lia;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj];lia. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_1_4.
