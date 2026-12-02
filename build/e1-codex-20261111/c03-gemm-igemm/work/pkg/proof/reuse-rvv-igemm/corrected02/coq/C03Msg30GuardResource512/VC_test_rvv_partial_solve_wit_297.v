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


Require Import C03Msg27Rvv512.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress C03Msg27Support.ClampVV C03IgemmSupport.ZeroNormalize C03Msg29bLoadSupport.IgemmLoadBounds.

Require Import C03Msg27Rvv512.Layouts C03Msg27Support.AddressEq.
Ltac guard_append a b :=
lazymatch a with
| nil => b
| cons ?p ?ps => let tail:=guard_append ps b in constr:(cons p tail)
end.
Ltac guard_leaves Q :=
lazymatch Q with
| coq_prop ?p => constr:(cons p (@nil Prop))
| andp ?A ?B => let a:=guard_leaves A in let b:=guard_leaves B in guard_append a b
| _ => constr:(@nil Prop)
end.
Ltac guard_prefix n ps :=
lazymatch n with
| O => constr:(True)
| S ?m => lazymatch ps with
  | cons ?p ?rest => let tail := guard_prefix m rest in constr:(p /\ tail)
  end
end.
Lemma proof_of_test_rvv_partial_solve_wit_297:C03Msg27Rvv512.unit_goal.test_rvv_partial_solve_wit_297.
Proof. unfold C03Msg27Rvv512.unit_goal.test_rvv_partial_solve_wit_297,C03Msg27Rvv512.unit_goal.test_rvv_partial_solve_wit_297_aux.
intro HUnused;clear HUnused.
lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
match goal with |- _ |-- ?Q => let leaves:=guard_leaves Q in let ps:=leaves in let P:=guard_prefix constr:(4%nat) ps in assert(HNewGuards:P)end.
{
subst;repeat rewrite sizeof_float in *.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
match goal with HCUR:ig_cursor N (KC ÷ 4)(KS ÷ 8)BA BW BC nc BA ?ww ?cc |- _=>
pose proof(ig_cursor_active N (KC ÷ 4)(KS ÷ 8) BA BW BC nc BA ww cc ltac:(lia)HCUR)as[HAL[HBA[HCC HWW]]]
end.
pose proof(aligned_remaining_group_bounds N nc 0 ((KS ÷ 8)*(KC ÷ 4))ltac:(lia)ltac:(lia)ltac:(lia)HAL ltac:(apply Z.mul_nonneg_nonneg;lia))as HG.

try rewrite HWW.
qcp_integer_normalize.
repeat multimatch goal with
| |-context[Z.quot ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.quot_0_l by lia
| |-context[Z.rem ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.rem_0_l by lia
end.
repeat split;first[assumption|reflexivity|lia].

}
unfold UndefStructPredvfloat32m4_t in *;normalize_register_fields;structural_checked.
Qed.
