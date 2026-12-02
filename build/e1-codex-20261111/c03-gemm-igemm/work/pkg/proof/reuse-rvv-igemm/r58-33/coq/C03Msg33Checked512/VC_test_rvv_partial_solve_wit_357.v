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


Require Import C03Msg33Rvv512.unit_goal C03Msg33Rvv512.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq.
Lemma proof_of_test_rvv_partial_solve_wit_357 : C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_357.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_357;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
match goal with HL : ?c <= 0, HP : 0 <= ?c |- _ =>let E:=fresh in assert(E:c=0)by(clear -HL HP;lia);subst c end;repeat rewrite Z.sub_0_r;
try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- pure_checked.
- cancel_checked.
Qed.
