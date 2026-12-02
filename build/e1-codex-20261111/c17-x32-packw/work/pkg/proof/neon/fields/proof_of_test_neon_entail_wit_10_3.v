From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From AUXLib Require Import int_auto.
From C17Phase Require Import PhaseFacts.
From C17Inner Require Import InnerGeometry.
From C17Word Require Import WordFacts.
From C17Geometry Require Import GeometryFacts.
From C17Finish Require Import TileFinish.
From C17Initial Require Import InitialFacts.
Ltac c17_open_initial :=
 unfold c17_initial_params in *;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Ltac c17_resource_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;poly_store_unfold;Rename pre_process_pure.
Ltac c17_arithmetic_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;c17_open_initial;poly_store_unfold;Rename pre_process_pure;
 repeat match goal with H:_ /\ _ |- _=>destruct H end.
Lemma proof_of_test_neon_entail_wit_10_3 : test_neon_entail_wit_10_3.
Proof. unfold test_neon_entail_wit_10_3. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 pose proof(c17_nc_pre F W G(pw_groups G-g)0(pw_channels G)ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(ring))as[Ha[Hcap0[Hcap1 Hbias]]].
 replace(pw_tile_weight G(pw_groups G-g)0)with(pw_group_weight G(pw_groups G-g))in Ha by(unfold pw_tile_weight,pw_group_weight;ring).
 pose proof(pw_storage_bounds F W G ltac:(assumption))as[[Hout HoutEnd][Hweights HweightsEnd]].
 rewrite !Z.sub_diag. cbn[Z.quot Z.rem].
 rewrite pw_tile_state_zero.
 entailer!.
 { change(pw_group_weight G(pw_groups G-g)=pw_tile_weight G(pw_groups G-g)0).
   unfold pw_group_weight,pw_tile_weight;ring. }
 replace(0*4)with 0 by ring;rewrite Z.add_0_r;exact Hcap0.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_10_3.
