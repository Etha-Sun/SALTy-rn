From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv128 Require Import kernel_goal StructLayout.
From C17Packw Require Import RvvGeometryFacts VectorWriteFacts RunCommute.
From C17Neon Require Import NeonMatchFacts.
From C17Geometry Require Import GeometryFacts.
From C17Phase Require Import PhaseFacts.
From C17Finish Require Import TileFinish.
From C17RvvLoops Require Import RvvLoopFacts.
From C17Inner Require Import InnerGeometry.
From C17Odd Require Import OddGeometry.
From AUXLib Require Import ListLib.
Lemma proof_of_test_rvv_entail_wit_14_1:test_rvv_entail_wit_14_1.
Proof. unfold test_rvv_entail_wit_14_1. right. intros. subst. assert(k=0)by lia. subst k.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 rewrite ?sizeof_uint,?Z.sub_0_r.
 rewrite !zdiv_equiv in *by lia.
 pose proof(c17_current_tile(pw_channels G)1 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 rewrite zdiv_equiv in Ht,Hcount by lia.
 set(gr:=pw_groups G-g_2)in *.
 set(tile:=(pw_channels G-1)/2)in *.
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htiles.
 pose proof(pw_tile_finished_odd G tile ltac:(lia)ltac:(lia))as Hfinish.
 pose proof(c17_rvv_next_tile_address F W G gr tile Hv ltac:(unfold gr;lia)ltac:(lia))as Hptr.
 replace(pw_groups G-(g_2-1))with(gr+1)by(unfold gr;ring).
 replace(pw_channels G-1+1)with(pw_channels G)by ring.
 replace(pw_depth G-0)with(pw_depth G)by ring.
 rewrite Hptr,Hfinish,pw_output_next_group,?pw_bias_at_next_group.
 rewrite pw_weight_advance with(F:=F)(W:=W)by assumption.
 entailer_with ltac:(lia).
 apply c17_odd_finish with(W:=W);assumption||lia.
 Qed.
Print Assumptions proof_of_test_rvv_entail_wit_14_1.
