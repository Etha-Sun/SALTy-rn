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
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03IgemmActual.unit_goal C03IgemmActual.Tactics.
Require Import C03IgemmSupport.PackedWhich C03IgemmSupport.IgemmFacts.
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

Ltac choose_case := lazymatch goal with |- _ |-- ?x || ?y => first[
 eapply derivable1_trans;[|apply(derivable1_orp_intros1 x y)];choose_case
 |eapply derivable1_trans;[|apply(derivable1_orp_intros2 x y)];choose_case]
 | _ => solve[entailer!] end.
Lemma proof_of_test_neon_which_implies_wit_65:test_neon_which_implies_wit_65.
Proof. unfold test_neon_which_implies_wit_65;lazymatch goal with |-or _ _=>left|_=>idtac end;intros;unfold ig_cursor in PreH3;destruct PreH3 as [H|H];[lia|];repeat match goal with H:_/\_ |- _=>destruct H end;qcp_integer_normalize;entailer!. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_which_implies_wit_65.
