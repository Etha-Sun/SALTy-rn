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
Lemma proof_of_test_neon_entail_wit_6_2 : test_neon_entail_wit_6_2.
Proof. unfold test_neon_entail_wit_6_2. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 rewrite !zdiv_equiv in *by lia.
 pose proof(c17_current_tile(pw_channels G)n ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Htile].
 rewrite zdiv_equiv in Ht,Htile by lia.
 assert(Hnexttile:(pw_channels G-(n-2))/2=(pw_channels G-n)/2+1).
 { replace(pw_channels G-(n-2))with(pw_channels G-n+1*2)by ring.
   rewrite Z.div_add by lia;ring. }
 pose proof(pw_tiles_arithmetic G ltac:(lia))as Htiles.
 pose proof(c17_tile_pointer_next F W G(pw_groups G-g)((pw_channels G-n)/2)ltac:(assumption)ltac:(lia)ltac:(lia))as Hptr.
 rewrite !Z.sub_0_r in *.
 rewrite Hnexttile.
 pose proof(c17_nc_pre F W G(pw_groups G-g)((pw_channels G-n)/2+1)(n-2)ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as[Ha[Hcap0[Hcap1 Hbias]]].
 replace(2*((pw_channels G-n)/2+1))with(pw_channels G-n+2)in Hbias by lia.
 assert(Hrem:Z.rem(pw_channels G-(n-2))2=0).
 { rewrite Z.rem_mod_nonneg by lia.
   replace(pw_channels G-(n-2))with(((pw_channels G-n)/2+1)*2)by lia.
   apply Z.mod_mul;lia. }
 assert(Hweight:pw_tile_weight G(pw_groups G-g)((pw_channels G-n)/2)+4*pw_depth G+4*pw_depth G=
 pw_tile_weight G(pw_groups G-g)((pw_channels G-n)/2+1))by(unfold pw_tile_weight;ring).
 rewrite Hweight,Hptr.
 replace(pw_channels G-(n-2))with(pw_channels G-n+2)by ring.
 replace(2*4)with 8 by ring. rewrite ?Z.add_0_r.
 entailer!.
 { apply c17_pair_finish with(W:=W);assumption||lia. }
 replace(pw_channels G-n+2)with(pw_channels G-(n-2))by ring;exact Hrem.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_6_2.
