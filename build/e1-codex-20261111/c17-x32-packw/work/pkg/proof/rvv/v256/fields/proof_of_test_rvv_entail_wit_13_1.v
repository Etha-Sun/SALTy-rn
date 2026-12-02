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
Lemma proof_of_test_rvv_entail_wit_13_1:test_rvv_entail_wit_13_1.
Proof. unfold test_rvv_entail_wit_13_1. right. intros. subst.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_bounds F W G Hv)as[[Houtbase Houtend][Hweightbase Hweightend]].
 pose proof(pw_storage_sizes F W G Hv)as[Hgs[Hnc[Hkc[Heb[Htiles Hbytes]]]]].
 set(gr:=pw_groups G-g_2)in *.
 assert(Hg:0<=gr<pw_groups G)by(unfold gr;lia).
 pose proof(c17_nc_pre F W G gr 0(pw_channels G)Hv Hg ltac:(lia)ltac:(lia)ltac:(ring))as[Hw[Hcap[Hbody Hbias]]].
 pose proof(c17_rvv_wrapped_next_tile_cap F W G gr 0(pw_channels G)Hv Hg ltac:(lia)ltac:(lia)ltac:(ring))as Hnextcap.
 rewrite ?Z.sub_diag,?Z.rem_0_l by lia.
 replace(0÷2)with 0 by reflexivity.
 rewrite pw_tile_state_zero.
 replace(pw_tile_weight G gr 0)with(pw_group_weight G gr)in Hw by(unfold pw_tile_weight,pw_group_weight;ring).
change(c17_bias_window F(pw_bias_at G gr 0)(pw_channels G))in Hbias.
 unfold c17_bias_window in Hbias.
 pose proof(pw_bias_at_nonzero F W G gr 0 Hv ltac:(lia)ltac:(lia)ltac:(assumption))as Hcurrent.
 specialize(Hbias ltac:(lia)).

 Exists (sublist 2 (Zlength ZM1_4) ZM1_4) (@nil Z).
 repeat rewrite logic_equiv_andp_assoc.
 assert(Hlen:Zlength(sublist 2(Zlength ZM1_4)ZM1_4)=Zlength ZM1_4-2).
 { apply Zlength_sublist;lia. }
 entailer_with ltac:(lia).
 all:try solve[unfold pw_group_weight,pw_tile_weight;f_equal;ring].
 Qed.
Print Assumptions proof_of_test_rvv_entail_wit_13_1.
