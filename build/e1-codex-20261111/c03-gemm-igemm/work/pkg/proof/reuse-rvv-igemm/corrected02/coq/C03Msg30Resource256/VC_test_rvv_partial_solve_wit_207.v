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
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg27Rvv256.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress.

Require Import C03Msg27Rvv256.Layouts C03Msg27Support.AddressEq.
Lemma proof_of_test_rvv_partial_solve_wit_207:C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_207.
Proof. unfold C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_207,C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_207_aux.
intro HUnused;clear HUnused.

lazymatch goal with |-or _ _=>left|_=>idtac end;intros;subst.
match goal with HM:input_mapping ?K ?Z ?O ?ES ?RS ?BS |-context[unsigned_last_nbits(unsigned_last_nbits(Znth ?j ?ES 0)64+?O)64]=>
pose proof(C03Msg30Support.SelectedAddress.selected_nonzero_cast K Z O ES RS BS j HM ltac:(lia)ltac:(lia))as HEq
end.
rewrite HEq;structural_checked.
Qed.
