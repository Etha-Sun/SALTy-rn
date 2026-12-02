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


Require Import C03Msg27Rvv128.unit_goal C03Msg27Rvv128.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03IgemmSupport.PackedWhich C03IgemmSupport.IgemmFacts.

Ltac pack_open := lazymatch goal with |- _ |-- ?Q =>
 multimatch Q with context[packed_except ?w ?n ?k ?W ?M ?g] =>
 let HG:=fresh in assert(HG:0<=g<group_count n k) by (apply group_index_C;lia);
 let HH:=fresh in pose proof(packed_open w n k W M g HG) as HH;
 unfold packed_cell in HH;sep_apply HH;entailer! end end.
Ltac pack_close := lazymatch goal with |- ?P |-- _ =>
 multimatch P with context[packed_except ?w ?n ?k ?W ?M ?g] =>
 let HG:=fresh in assert(HG:0<=g<group_count n k) by (apply group_index_C;lia);
 let HH:=fresh in pose proof(packed_close w n k W M g HG) as HH;
 unfold packed_cell in HH;sep_apply HH;entailer! end end.
Lemma proof_of_test_rvv_which_implies_wit_123:C03Msg27Rvv128.unit_goal.test_rvv_which_implies_wit_123.
Proof. unfold C03Msg27Rvv128.unit_goal.test_rvv_which_implies_wit_123;left;intros;subst;repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *);repeat rewrite Z.add_0_r in *;qcp_zero_normalize;set (i:=KS ÷ 8-p) in *;pose proof(PtrArray.missing_i_Zlength BA i 0 (KS ÷ 8) Entries) as HL;prop_apply HL;Intros_p HLen;pose proof(PtrArray.missing_i_merge_to_full BA i (KS ÷ 8) (Znth i Entries 0) Entries ltac:(lia)) as HH;unfold StorePtrAsElement.storeA in HH;rewrite Snaive_C_Rules64.ptr_size_Z_eq_8 in HH;replace(BA+i*8)with(BA+8*i)in HH by ring;rewrite replace_Znth_Znth in HH by lia;sep_apply HH;entailer_with ltac:(first[assumption|reflexivity|lia]). Qed.
