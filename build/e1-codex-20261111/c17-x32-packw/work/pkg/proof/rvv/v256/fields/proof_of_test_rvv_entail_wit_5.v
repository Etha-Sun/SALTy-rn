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
Lemma proof_of_test_rvv_entail_wit_5:test_rvv_entail_wit_5.
Proof. unfold test_rvv_entail_wit_5. right. intros. subst. assert(k=0)by lia. subst k.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as[Hg0[Hnc0[Hkc0[Heb[Htiles0 Hbytes]]]]].
 pose proof(c17_current_tile(pw_channels G)n ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 rewrite !zdiv_equiv in *by lia.
 set(gr:=pw_groups G-g_2)in *.
 set(tile:=(pw_channels G-n)/2)in *.
 assert(Hg:0<=gr<pw_groups G)by(unfold gr;lia).
 assert(Hnexttile:(pw_channels G-(n-4))/2=tile+2).
 { unfold tile. replace(pw_channels G-(n-4))with(pw_channels G-n+2*2)by ring.
   rewrite Z.div_add by lia. ring. }
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htilearith.
 pose proof(c17_rvv_next_tile_address F W G gr(tile+1)Hv Hg ltac:(lia))as Hptr.
 pose proof(c17_nc_pre F W G gr(tile+2)(n-4)Hv Hg ltac:(lia)ltac:(lia)ltac:(lia))as[Hw[Hcap[Hcapbody Hbias]]].
 pose proof(c17_rvv_wrapped_next_tile_cap F W G gr(tile+2)(n-4)Hv Hg ltac:(lia)ltac:(lia)ltac:(lia))as Hcapnext.
 replace(tile+1+1)with(tile+2)in Hptr by ring.
 rewrite Hnexttile,Hptr.
 replace(pw_tile_weight G gr tile+12*pw_depth G+4*(pw_depth G-0))
 with(pw_tile_weight G gr(tile+2))by(unfold pw_tile_weight;ring).
 replace(pw_depth G-0)with(pw_depth G)by ring.
 assert(Hrem:Z.rem(pw_channels G-(n-4))2=0).
 { rewrite Z.rem_mod_nonneg by lia.
   replace(pw_channels G-(n-4))with((tile+2)*2)by lia. apply Z.mod_mul;lia. }
 replace(2*(tile+2))with(pw_channels G-(n-4))in Hbias by lia.
unfold c17_bias_window in Hbias.
 pose proof(pw_bias_at_nonzero F W G gr(pw_channels G-(n-4))Hv ltac:(lia)ltac:(lia)ltac:(assumption))as Hcurrent.
 specialize(Hbias ltac:(lia)).
 replace(pw_bias_at G gr(pw_channels G-n+4))
 with(pw_bias_at G gr(pw_channels G-(n-4)))by(f_equal;ring).
 entailer_with ltac:(lia).
 apply c17_four_finish with(W:=W);assumption||lia. Qed.
Print Assumptions proof_of_test_rvv_entail_wit_5.
