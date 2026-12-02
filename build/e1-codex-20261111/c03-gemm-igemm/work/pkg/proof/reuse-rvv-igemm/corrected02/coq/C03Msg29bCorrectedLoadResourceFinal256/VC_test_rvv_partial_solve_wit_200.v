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


Require Import C03Msg27Rvv256.unit_goal C03Msg27Rvv256.Layouts C03IgemmActual.Tactics C03Msg27Support.EntryBounds C03Msg27Support.AddressEq C03Msg29bLoadSupport.IgemmLoadBounds.
Lemma proof_of_test_rvv_partial_solve_wit_200:C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_200.
Proof. unfold C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_200,C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_200_aux;intro HP;clear HP;lazymatch goal with|-or _ _=>left|_=>idtac end;intros;subst;repeat rewrite sizeof_float in *.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
match goal with HCUR:ig_cursor ?NN ?DK ?EE ?AB ?WB ?CB ?NC ?AA ?WW ?CC|-_=>pose proof(ig_cursor_active NN DK EE AB WB CB NC AA WW CC ltac:(lia)HCUR)as[HAL[HBA[HCC HWW]]]end.
match goal with HWF:packed_wf ?NN ?Depth ?Weights ?Masks|-_=>pose proof(aligned_remaining_prefix NN nc 0 Depth Weights Masks 8 ltac:(lia)ltac:(lia)ltac:(lia) HAL ltac:(nia)HWF ltac:(lia)ltac:(lia))as HP end.
pose proof(Z.quot_le_lower_bound(N+7)8 1 ltac:(lia)ltac:(lia))as HPanel.
assert(HU2:0<=2*(8*((KS ÷ 8)*(KC ÷ 4)+1))<2^64)by(change(0<=2*(8*((KS ÷ 8)*(KC ÷ 4)+1))<18446744073709551616);nia).
assert(HU3:0<=3*(8*((KS ÷ 8)*(KC ÷ 4)+1))<2^64)by(change(0<=3*(8*((KS ÷ 8)*(KC ÷ 4)+1))<18446744073709551616);nia).
try rewrite(unsigned_last_nbits_eq _ _ HU2)in *;try rewrite(unsigned_last_nbits_eq _ _ HU3)in *.
rewrite HWW in *;clear HWW;qcp_integer_normalize.
repeat multimatch goal with
| |-context[Z.quot ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.quot_0_l by lia
| |-context[Z.div ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.div_0_l by lia
| |-context[Z.rem ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.rem_0_l by lia
| |-context[Z.modulo ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.mod_0_l by lia
end.
unfold UndefStructPredvfloat32m4_t in *;normalize_register_fields;structural_checked. Qed.
