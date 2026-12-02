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
Lemma proof_of_test_rvv_entail_wit_3:test_rvv_entail_wit_3.
Proof. unfold test_rvv_entail_wit_3. right. intros. subst.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as[Hg0[Hnc0[Hkc0[Heb[Htiles Hbytes]]]]].
 pose proof(c17_current_tile(pw_channels G)n ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Hcount].
 set(gr:=pw_groups G-g_2)in *.
 set(tile:=(pw_channels G-n)÷2)in *.
 assert(Hg:0<=gr<pw_groups G)by(unfold gr;lia).
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htilearith.
 pose proof(c17_rvv_next_tile_address F W G gr tile Hv Hg ltac:(lia))as Hptr.
 pose proof(c17_four_inner F W G gr tile 0 Hv Hg Ht ltac:(lia)ltac:(lia))as[Hw0[Hw1[Hw2[Hw3[Ho0 Ho1]]]]].
 replace(pw_depth G-0)with(pw_depth G)in Hw0,Hw1,Hw2,Hw3,Ho0,Ho1 by ring.
 replace(2*(pw_depth G-0))with(2*pw_depth G)in Ho0,Ho1 by ring.
 lazymatch type of Ho0 with pw_write_window W ?p ?n=>replace p with(pw_tile_output G gr tile+8)in Ho0 by ring end.
 lazymatch type of Ho1 with pw_write_window W ?p ?n=>replace p with(pw_tile_output G gr(tile+1)+8)in Ho1 by ring end.
 pose proof(c17_span_caps W _ _ Ho0)as[Hcap0 Hcaps0].
 pose proof(c17_span_caps W _ _ Ho1)as[Hcap1 Hcaps1].
 rewrite ?sizeof_uint,?Z.sub_diag,Hptr.
 replace(0÷4)with 0 by reflexivity.
 replace((pw_bias_at G gr(pw_channels G-n)+2*4-pw_bias_at G gr(pw_channels G-n))÷4)with 2 by(replace(pw_bias_at G gr(pw_channels G-n)+2*4-pw_bias_at G gr(pw_channels G-n))with 8 by ring;reflexivity).
 replace(pw_depth G-pw_depth G)with 0 by ring.
 rewrite c17_four_progress_zero.

 pose proof(pw_bias_at_nonzero F W G gr(pw_channels G-n)Hv ltac:(lia)ltac:(lia)ltac:(assumption))as Hcurrent.
 pose proof(pw_bias_at_step_present G gr(pw_channels G-n)4 ltac:(lia))as Hbiasnext.
 rewrite c17_rvv_bias_store by lia.
 rewrite c17_rvv_bias_store_offset by lia.
 unfold c17_header,pw_header,pw_tile_bias.
 destruct(Z.eqb_spec(pw_bias G)0)as[Hz|Hnz];[lia|]. cbn[negb].
 destruct(Z.ltb_spec(2*tile+1)(pw_channels G));[|lia].
 destruct(Z.ltb_spec(2*(tile+1)+1)(pw_channels G));[|lia].
 unfold pw_bias_at in *.
 destruct(Z.eqb_spec(pw_bias G)0);[lia|].
 replace(2*tile)with(pw_channels G-n)by lia.
 replace(2*(tile+1))with(pw_channels G-n+2)by lia.
 entailer_with ltac:(lia).
 all:try f_equal;try ring.

 all:try solve[f_equal;first[ring|f_equal;ring]].
 all:multimatch goal with
 |H:pw_window ?f ?b ?n|-pw_window ?f ?a ?n=>solve[replace a with b by ring;exact H]
 end.
 Qed.
Print Assumptions proof_of_test_rvv_entail_wit_3.
