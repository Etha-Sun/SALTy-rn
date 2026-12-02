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


Require Import C03Msg27Rvv512.unit_goal C03Msg27Rvv512.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03StoreWitness.Witness.
Lemma proof_of_test_rvv_which_implies_wit_134:C03Msg27Rvv512.unit_goal.test_rvv_which_implies_wit_134.
Proof. unfold C03Msg27Rvv512.unit_goal.test_rvv_which_implies_wit_134;left;intros;subst;repeat rewrite sizeof_float in *;qcp_zero_normalize;Exists V_2;pose proof(store_witness_close 1 BC SC N ((KS ÷ 8)*(KC ÷ 4)) (cons(flat_inputs Blocks Refs (KC ÷ 4)) nil) W lo hi (uniform (N-nc+0)) 0 (N-nc+0) vl V_2 D ltac:(lia) ltac:(lia) ltac:(unfold uniform;lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(repeat rewrite Z.add_0_r;assumption))as HH;qcp_zero_normalize;sep_apply HH;entailer_with ltac:(first[assumption|reflexivity|lia]). Qed.
