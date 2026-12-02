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
Lemma proof_of_test_rvv_entail_wit_15:test_rvv_entail_wit_15.
Proof. unfold test_rvv_entail_wit_15. right. intros. subst.
 assert(Hv:pw_program_storage F W G)by assumption.
 pose proof(pw_storage_sizes F W G Hv)as[Hg[Hnc[Hkc[Heb[Htiles Hbytes]]]]].
 pose proof(proj1(proj2 Hv))as Hnd.
 pose proof(c17_nc_pre F W G 0 0(pw_channels G)Hv ltac:(lia)ltac:(lia)ltac:(lia)ltac:(ring))as[Hwin[Hcap[Hbody Hbias]]].
 pose proof(c17_rvv_next_tile_cap F W G 0 0(pw_channels G)Hv ltac:(lia)ltac:(lia)ltac:(lia)ltac:(ring))as Hnextcap.
 pose proof(c17_rvv_next_tile_address F W G 0 0 Hv ltac:(lia)ltac:(lia))as Hnext.
 unfold pw_tile_weight in Hwin.
 unfold pw_tile_output in Hcap,Hbody,Hnextcap,Hnext.
 repeat progress rewrite ?Z.mul_0_l,?Z.mul_0_r,?Z.add_0_l,?Z.add_0_r,?Z.mul_1_l,?Z.mul_1_r in Hwin,Hcap,Hbody,Hnextcap,Hnext.
 lazymatch type of Hwin with pw_window F ?p ?n=>replace p with(pw_weights G)in Hwin by ring end.
 lazymatch type of Hcap with c17_store_cap W ?p ?a ?t ?n=>replace p with(pw_output_base G)in Hcap by ring end.
 lazymatch type of Hnextcap with c17_store_cap W ?p ?a ?t ?n=>replace p with(pw_output_base G+pw_tile_bytes G)in Hnextcap by ring end.
 replace(pw_output_base G+0)with(pw_output_base G)in Hnext by ring.
 lazymatch type of Hnext with ?L = ?R=>replace R with(pw_output_base G+pw_tile_bytes G)in Hnext by ring end.
 change(c17_bias_window F(pw_bias_at G 0 0)(pw_channels G))in Hbias.
 rewrite pw_bias_at_initial in Hbias. unfold c17_bias_window in Hbias.
 try specialize(Hbias ltac:(assumption)).
 rewrite ?sizeof_uint.
 rewrite(c17_rvv_pair_stride F W G Hv).
 rewrite ?Hnext.
 rewrite ?Z.sub_diag.
 try replace(0÷2)with 0 by reflexivity.
 rewrite ?Z.rem_0_l by lia.
 rewrite ?pw_bias_at_initial,?pw_tile_state_zero,?pw_group_state_zero.
 unfold pw_group_weight,pw_tile_weight,pw_tile_output.
 rewrite ?Z.mul_0_l,?Z.mul_0_r,?Z.add_0_l,?Z.add_0_r.
 change(rv_vmv_v_x_u32_list 2 0)with[0;0].
 change(rv_vmv_v_x_u32_list 32 0)with[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0].
 rewrite !Zlength_app.
 cbn[Zlength Znth app nth].
 entailer_with ltac:(lia).
 all: try solve[rewrite !Zlength_cons,Zlength_nil;lia|assumption]. Qed.
Print Assumptions proof_of_test_rvv_entail_wit_15.
