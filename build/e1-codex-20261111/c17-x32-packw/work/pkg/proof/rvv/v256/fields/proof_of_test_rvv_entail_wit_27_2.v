From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv256 Require Import kernel_goal StructLayout.
From C17Packw Require Import RvvGeometryFacts VectorWriteFacts RunCommute.
From C17Neon Require Import NeonMatchFacts.
From C17Geometry Require Import GeometryFacts.
From C17Phase Require Import PhaseFacts.
From C17Finish Require Import TileFinish.
From C17RvvLoops Require Import RvvLoopFacts.
From C17Inner Require Import InnerGeometry.
From C17Odd Require Import OddGeometry.
From AUXLib Require Import ListLib.
Lemma proof_of_test_rvv_entail_wit_27_2:test_rvv_entail_wit_27_2.
Proof. unfold test_rvv_entail_wit_27_2. right. intros. subst.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 rewrite ?sizeof_uint,?Z.sub_0_r in *.
 rewrite !zdiv_equiv in *by lia.
 pose proof(c17_current_tile(pw_channels G)0 ltac:(lia)ltac:(rewrite Z.sub_0_r,<-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 rewrite zdiv_equiv in Ht,Hcount by lia.
 rewrite Z.sub_0_r in Ht,Hcount.
 set(gr:=pw_groups G-g)in *.
 set(tile:=pw_channels G/2)in *.
 pose proof(pw_tile_finished_even G tile ltac:(lia)ltac:(lia))as Hfinish.
 replace(pw_groups G-(g-1))with(gr+1)by(unfold gr;ring).
 rewrite Hfinish,pw_output_next_group,?pw_bias_at_next_group.
 rewrite pw_weight_advance with(F:=F)(W:=W)by assumption.
 entailer_with ltac:(lia).
 symmetry. apply pw_group_state_step;unfold gr;lia.
 Qed.
Print Assumptions proof_of_test_rvv_entail_wit_27_2.
