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


Require Import C03Msg33Rvv128.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress.
Lemma proof_of_test_rvv_partial_solve_wit_208_pure : C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_208_pure.
Proof. unfold C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_208_pure;lazymatch goal with |-or _ _=>left|_=>idtac end;intros;try subst kc_pre;try subst ks_pre.
try match goal with |-context[input_window ?B ?R ?K ?e] =>
assert(HKwin:0<K)by(pose proof(Z.quot_le_lower_bound KC 4 1 ltac:(lia)ltac:(lia));lia);
pose proof(mapping_reference_valid K ZE OF Entries R B e HKwin ltac:(assumption)ltac:(lia))as HValid;
pose proof(reference_values_length B (reference_at R e) K HValid)as HLen;
change(Zlength(input_window B R K e)=K)in HLen
end.
try subst kc_pre;try subst ks_pre.
match goal with HB:?a < ?ee, HE:?ee = ?b + 4*Z.land ?ke (Z.lnot 3), HK: ?ke = ?kb ÷ 4,
 HR:Z.rem(?a - ?b)4=0, HL:?b <= ?a, HQM:Z.rem(Z.quot(?a - ?b)4)4=0,HKB:4 <= ?kb |- _ =>
 pose proof HB as HBound;rewrite HE,HK in HBound;
 pose proof(Z.quot_rem (a-b)4 ltac:(lia))as HD;
 assert(HQ:0<=Z.quot(a-b)4)by(apply Z.quot_pos;clear -HL;lia);
 assert(HBq:Z.quot(a-b)4<Z.land(kb ÷ 4)(Z.lnot 3))by(clear -HD HBound HR;lia);
 assert(HKq:0<=kb ÷ 4)by(apply Z.quot_pos;clear -HKB;lia);
 pose proof(C03Msg27Support.RvvArithmetic.unroll_four_bounds (kb ÷ 4)(Z.quot(a-b)4)HKq HQ HQM HBq)as HU;
 first[clear -HU HR HQ HLen|clear -HU HR HQ]
end.
unfold derivable1,andp,coq_prop;intros heap HHeap;repeat split;lia. Qed.
