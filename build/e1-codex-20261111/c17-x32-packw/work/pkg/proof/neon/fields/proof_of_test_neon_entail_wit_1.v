From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17Geometry Require Import GeometryFacts.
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
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof. unfold test_neon_entail_wit_1. right. intros. c17_open_initial. subst.
 pose proof(c17_nc_pre F W G 0 0 (pw_channels G) ltac:(assumption)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(ring))as[Hw[Hcap[Hbody Hbias]]].
 pose proof(pw_storage_sizes F W G ltac:(assumption))as Hsizes.
 assert(Hnd:NoDup W)by(match goal with Hv:pw_program_storage F W G |- _ =>exact(proj1(proj2 Hv))end).
 replace(pw_tile_weight G 0 0)with(pw_weights G)in Hw by(unfold pw_tile_weight;ring).
 replace(pw_tile_output G 0 0)with(pw_output_base G)in Hcap,Hbody by(unfold pw_tile_output;ring).
 change(c17_bias_window F(pw_bias_at G 0 0)(pw_channels G))in Hbias.
 rewrite pw_bias_at_initial in Hbias.
 Exists [0;0;0;0].
 rewrite !Z.sub_diag. cbn[Z.quot].
 rewrite pw_tile_state_zero,pw_group_state_zero,pw_bias_at_initial.
 unfold pw_group_weight,pw_tile_weight,pw_tile_output.
 rewrite ?Z.mul_0_l,?Z.mul_0_r,?Z.add_0_l,?Z.add_0_r.
 entailer!. Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
