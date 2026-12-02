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
Lemma proof_of_test_rvv_entail_wit_11:test_rvv_entail_wit_11.
Proof. unfold test_rvv_entail_wit_11. right. intros. subst. assert(n=1)by lia. subst n.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as[Hg0[Hnc0[Hkc0[Heb[Htiles Hbytes]]]]].
 pose proof(c17_current_tile(pw_channels G)1 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 set(gr:=pw_groups G-g)in *.
 set(tile:=(pw_channels G-1)÷2)in *.
 assert(Hg:0<=gr<pw_groups G)by(unfold gr;lia).
 pose proof(pw_tile_odd_pre F W G gr tile Hv Hg Ht ltac:(lia))as Hpre.
 pose proof(c17_odd_inner F W(pw_tile_weight G gr tile)(pw_tile_output G gr tile+8)(pw_depth G)0 Hpre ltac:(lia))as[Hw Hout].
 lazymatch type of Hw with pw_window F ?p ?n=>replace p with(pw_tile_weight G gr tile)in Hw by ring;replace n with(pw_depth G)in Hw by ring end.
 lazymatch type of Hout with pw_write_window W ?p ?n=>replace p with(pw_tile_output G gr tile+8)in Hout by ring;replace n with(2*pw_depth G)in Hout by ring end.
 pose proof(c17_span_caps W(pw_tile_output G gr tile+8)(pw_depth G)Hout)as[Hcap Hcaps].
 rewrite ?sizeof_uint,?Z.sub_diag.
 try replace(0÷4)with 0 by reflexivity.
 replace(pw_tile_output G gr tile+2*4)with(pw_tile_output G gr tile+8)by ring.
 rewrite c17_odd_progress_zero.
pose proof(pw_bias_at_nonzero F W G gr(pw_channels G-1)Hv ltac:(lia)ltac:(lia)ltac:(assumption))as Hcurrent.
 pose proof(pw_bias_at_step_present G gr(pw_channels G-1)1 ltac:(lia))as Hbiasnext.
 rewrite c17_rvv_bias_one by lia.
 rewrite c17_odd_header with(W:=W)by(assumption||lia).
 unfold pw_header_run. replace(2*tile)with(pw_channels G-1)by lia.
 destruct(Z.eqb_spec(pw_bias_at G gr(pw_channels G-1))0)as[Hz|Hnz];[lia|].
 entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_11.
