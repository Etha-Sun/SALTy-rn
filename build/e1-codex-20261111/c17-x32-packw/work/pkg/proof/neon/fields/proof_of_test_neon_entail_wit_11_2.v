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
Lemma proof_of_test_neon_entail_wit_11_2 : test_neon_entail_wit_11_2.
Proof. unfold test_neon_entail_wit_11_2. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 rewrite !Z.sub_0_r in *.
 rewrite !zdiv_equiv in *by lia.
 pose proof(c17_current_tile(pw_channels G)1 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Htile].
 rewrite zdiv_equiv in Ht,Htile by lia.
 pose proof(pw_tile_finished_odd G((pw_channels G-1)/2)ltac:(lia)ltac:(lia))as Hfinish.
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htiles.
 pose proof(c17_tile_pointer_next F W G(pw_groups G-g_3)((pw_channels G-1)/2)ltac:(assumption)ltac:(lia)ltac:(lia))as Hptr.
 replace(pw_groups G-(g_3-1))with(pw_groups G-g_3+1)by ring.
 replace(pw_channels G-1+1)with(pw_channels G)by ring.
 rewrite Hptr,Hfinish,pw_output_next_group,pw_bias_at_next_group.
 rewrite pw_weight_advance with(F:=F)(W:=W)by assumption.
 entailer!.
 apply c17_odd_finish with(W:=W);assumption||lia.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_11_2.
