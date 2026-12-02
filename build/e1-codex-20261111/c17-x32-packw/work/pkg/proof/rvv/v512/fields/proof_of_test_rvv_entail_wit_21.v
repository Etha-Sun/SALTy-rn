From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv512 Require Import kernel_goal StructLayout.
From C17Packw Require Import RvvGeometryFacts VectorWriteFacts RunCommute.
From C17Neon Require Import NeonMatchFacts.
From C17Geometry Require Import GeometryFacts.
From C17Phase Require Import PhaseFacts.
From C17Finish Require Import TileFinish.
From C17RvvLoops Require Import RvvLoopFacts.
From C17Inner Require Import InnerGeometry.
From C17Odd Require Import OddGeometry.
From AUXLib Require Import ListLib.
Lemma proof_of_test_rvv_entail_wit_21:test_rvv_entail_wit_21.
Proof. unfold test_rvv_entail_wit_21. right. intros. subst.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as[Hg0[Hnc0[Hkc0[Heb[Htiles Hbytes]]]]].
 pose proof(c17_current_tile(pw_channels G)n_3 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 set(gr:=pw_groups G-g_4)in *.
 set(tile:=(pw_channels G-n_3)÷2)in *.
 set(vl:=vsl_app vf2 k)in *.
 assert(Hg:0<=gr<pw_groups G)by(unfold gr;lia).
 pose proof(pw_tile_pair_pre F W G gr tile Hv Hg Ht ltac:(lia))as Hpre.
 pose proof(c17_pair_inner F W(pw_tile_weight G gr tile)(pw_tile_weight G gr tile+4*pw_depth G)
 (pw_tile_output G gr tile+8)(pw_depth G)(pw_depth G-(k-vl))Hpre ltac:(lia))as[Hw0[Hw1 Hout]].
 replace(pw_depth G-(pw_depth G-(k-vl)))with(k-vl)in Hw0,Hw1,Hout by ring.
 pose proof(c17_span_caps W(pw_tile_output G gr tile+8+8*(pw_depth G-(k-vl)))(k-vl)Hout)as[Hcap Hcaps].
 rewrite ?sizeof_uint,?Z.sub_diag,?rv_vundefined_identity.
 try replace(0÷4)with 0 by reflexivity.
 replace(pw_tile_output G gr tile+(2+2*(pw_depth G-k))*4)
 with(pw_tile_output G gr tile+8+8*(pw_depth G-k))by ring.
 replace(pw_depth G-(k-vl))with(pw_depth G-k+vl)by ring.
 entailer_with ltac:(lia).
 all: try solve[rewrite c17_rvv_pair_store by(assumption||lia);rewrite c17_pair_progress_chunk by lia;reflexivity].
 all: multimatch goal with
 | H:pw_window ?f ?b ?n |-pw_window ?f ?a ?n=>solve[replace a with b by ring;exact H]
 | H:c17_store_cap ?w ?b ?n ?i ?c |-c17_store_cap ?w ?a ?n ?i ?c=>solve[replace a with b by ring;exact H]
 end. Qed.
Print Assumptions proof_of_test_rvv_entail_wit_21.
