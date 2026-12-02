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
Ltac solve_outer_cursor := unfold cursor_state;
lazymatch goal with |- ?rem=0 \/ _ =>
 destruct(Z.eq_dec rem 0) as [HZ|HZ];[left;assumption|right];
 repeat multimatch goal with H:Z.div ?x 8 = ?rhs |-context[Z.div ?x 8] => progress rewrite H end;
 repeat first[assumption|reflexivity|apply conj];lia end.
Ltac pure_checked := unfold derivable1,andp,coq_prop;intros;
 repeat first[assumption|reflexivity|apply conj|solve[apply cursor_done;reflexivity]|solve[solve_outer_cursor]];lia.
Ltac cancel_checked := forget_arrays_checked;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac structural_checked := lazymatch goal with |- _ |-- ?Q => first[
 only_pure Q;pure_checked
 |repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;[pure_checked|cancel_checked]
 |cancel_checked] end.
From C03ZeroNormalize Require Import ZeroNormalize.
From C03FunctionalJoins Require Import ZeroPlus.
From C03Gemm Require Import ProbeGeometry.
From C03CursorPointer Require Import CursorPointer.
Lemma proof_of_test_neon_entail_wit_12_1:test_neon_entail_wit_12_1.
Proof. unfold test_neon_entail_wit_12_1;intros;Left;repeat rewrite sizeof_float in *;qcp_zero_normalize;unfold probe_geometry in *;repeat match goal with H : _ /\ _ |- _ => destruct H end;assert(HCN:cn_stride=32) by assumption;rewrite HCN in *;pose proof(panel_next_C N0 nc ltac:(lia) ltac:(lia) ltac:(assumption)) as [HPNext HMNext];pose proof(row_cursor_capacity BA0 SA0 MR0 (KC0) 0 (KC0) (row_alias MR0 0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLA0 HUA0];pose proof(row_cursor_capacity BC0 SC0 MR0 (4*N0) 0 (4*N0) (row_alias MR0 0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLC0 HUC0];rewrite(u64_input_back a0 AB0 KC0 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia));rewrite(u64_output_next CB0 (4*(N0-nc)) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));pose proof(row_cursor_capacity BA0 SA0 MR0 (KC0) 0 (KC0) (row_alias MR0 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLA1 HUA1];pose proof(row_cursor_capacity BC0 SC0 MR0 (4*N0) 0 (4*N0) (row_alias MR0 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLC1 HUC1];rewrite(u64_input_back a1 AB1 KC0 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia));rewrite(u64_output_next CB1 (4*(N0-nc)) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));pose proof(row_cursor_capacity BA0 SA0 MR0 (KC0) 0 (KC0) (row_alias MR0 2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLA2 HUA2];pose proof(row_cursor_capacity BC0 SC0 MR0 (4*N0) 0 (4*N0) (row_alias MR0 2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLC2 HUC2];rewrite(u64_input_back a2 AB2 KC0 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia));rewrite(u64_output_next CB2 (4*(N0-nc)) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));pose proof(row_cursor_capacity BA0 SA0 MR0 (KC0) 0 (KC0) (row_alias MR0 3) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLA3 HUA3];pose proof(row_cursor_capacity BC0 SC0 MR0 (4*N0) 0 (4*N0) (row_alias MR0 3) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(split;assumption) ltac:(assumption)) as [HLC3 HUC3];rewrite(u64_input_back a3 AB3 KC0 ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia));rewrite(u64_output_next CB3 (4*(N0-nc)) 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));repeat rewrite FloatArray.undef_full_empty in *;qcp_zero_plus;normalize_register_addresses;structural_checked. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_12_1.
