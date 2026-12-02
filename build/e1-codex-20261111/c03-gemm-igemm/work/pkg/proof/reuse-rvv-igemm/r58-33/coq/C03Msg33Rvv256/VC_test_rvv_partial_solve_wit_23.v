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


Require Import C03Msg33Rvv256.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic.

Require Import C03Msg33Rvv256.Layouts C03Msg27Support.AddressEq.
Lemma proof_of_test_rvv_partial_solve_wit_23:C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_23.
Proof. unfold C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_23,C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_23_aux.
intro HUnused;clear HUnused.

lazymatch goal with |-or _ _=>left|_=>idtac end;intros;subst.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
match goal with
| HB:?a < ?b+4*Z.land (KC ÷ 4)(Z.lnot 3),
  HR:Z.rem (?a - ?b) 4=0 |- _ =>
 pose proof(Z.quot_rem (a-b) 4 ltac:(lia))as HD;
 assert(HQ:0<=Z.quot(a-b)4)by (apply Z.quot_pos;lia);
 assert(HB':Z.quot(a-b)4<Z.land(KC ÷ 4)(Z.lnot 3))by lia;
 pose proof(C03Msg27Support.RvvArithmetic.unroll_four_bounds (KC ÷ 4)(Z.quot(a-b)4)HK HQ ltac:(lia)HB')as HU
end.
unfold UndefStructPredvfloat32m4_t in *;normalize_register_fields;structural_checked.
Qed.
