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


Require Import C03Msg27Rvv256.unit_goal C03Msg27Rvv256.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.EntryBounds.
Lemma proof_of_test_rvv_entail_wit_1:C03Msg27Rvv256.unit_goal.test_rvv_entail_wit_1.
Proof. unfold C03Msg27Rvv256.unit_goal.test_rvv_entail_wit_1;left;intros;subst;repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;change Arch64.ptr_size_Z with 8 in *;qcp_zero_normalize;
repeat match goal with H:Zlength ?T=0 |- _ =>let E:=fresh in assert(E:T=nil)by(apply zero_length_tail;exact H);subst T end;
repeat rewrite app_nil_r in *;
pose proof(Z.quot_pos KC 4 ltac:(lia) ltac:(lia))as HK;
pose proof(Z.quot_pos KS 8 ltac:(lia) ltac:(lia))as HE;
pose proof(packed_tile_bounds N (KC ÷ 4) (KS ÷ 8) BW ltac:(lia) HK HE ltac:(lia) ltac:(assumption))as [HD [HD1 HT]];
assert(HU:0<=((KS ÷ 8)*(KC ÷ 4))<2^64)by(change(0<=((KS ÷ 8)*(KC ÷ 4))<18446744073709551616);nia);
assert(HU1:0<=1+((KS ÷ 8)*(KC ÷ 4))<2^64)by(change(0<=1+((KS ÷ 8)*(KC ÷ 4))<18446744073709551616);nia);
assert(HU8:0<=8*(1+((KS ÷ 8)*(KC ÷ 4)))<2^64)by(change(0<=8*(1+((KS ÷ 8)*(KC ÷ 4)))<18446744073709551616);nia);
rewrite(unsigned_last_nbits_eq _ _ HU),(unsigned_last_nbits_eq _ _ HU1),(unsigned_last_nbits_eq _ _ HU8);
pose proof(ig_cursor_initial N (KC ÷ 4) (KS ÷ 8) BA BW BC ltac:(lia))as HC;
structural_checked. Qed.
