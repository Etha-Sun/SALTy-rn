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


Require Import C03Msg33Rvv512.unit_goal C03Msg33Rvv512.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize.
Lemma proof_of_test_rvv_entail_wit_3:C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_3.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_3;left;intros;repeat multimatch goal with H : ?x = ?e |- _ => is_var x;let t:=type of x in constr_eq t Z;subst x end;repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;change Arch64.ptr_size_Z with 8 in *;repeat match goal with H:selected_address _ _ _=input_address _ _ _ |- _ => progress rewrite H in * end;qcp_zero_normalize;Exists V3 V2 V1 V0;qcp_zero_normalize;pose proof(Z.quot_rem KC 4 ltac:(lia))as HCoordinate;pose proof(Z.quot_pos KC 4 ltac:(lia) ltac:(lia))as HPositive;structural_checked. Qed.
