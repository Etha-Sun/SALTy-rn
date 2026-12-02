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
Lemma proof_of_test_neon_entail_wit_2_2 : test_neon_entail_wit_2_2.
Proof. unfold test_neon_entail_wit_2_2. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 pose proof(c17_current_tile(pw_channels G)n ltac:(lia)ltac:(first[assumption|rewrite <-Z.rem_mod_nonneg by lia;assumption]))as[Ht Htile].
 rewrite !zdiv_equiv in * by lia.
 pose proof(pw_tile_pair_pre F W G(pw_groups G-g)((pw_channels G-n)/2)ltac:(assumption)ltac:(lia)Ht ltac:(lia))as Hp.
 pose proof(c17_pair_inner F W(pw_tile_weight G(pw_groups G-g)((pw_channels G-n)/2))
 (pw_tile_weight G(pw_groups G-g)((pw_channels G-n)/2)+4*pw_depth G)
 (pw_tile_output G(pw_groups G-g)((pw_channels G-n)/2)+8)(pw_depth G)0 Hp ltac:(lia))as[Ha[Hb Hspan]].
 rewrite ?Z.mul_0_r,?Z.add_0_r,?Z.sub_0_r in Ha,Hb,Hspan.
 pose proof(c17_span_caps W(pw_tile_output G(pw_groups G-g)((pw_channels G-n)/2)+8)(pw_depth G)Hspan)as[Hcap0[Hcap1 Hcap2]].
 assert(Hbase:pw_bias G=0)by(apply(proj1(pw_bias_at_null_iff F W G(pw_groups G-g)(pw_channels G-n)ltac:(assumption)ltac:(lia)ltac:(lia)));lia).
 assert(Hnext:pw_bias_at G(pw_groups G-g)(pw_channels G-n+2)=0)by(apply(proj2(pw_bias_at_null_iff F W G(pw_groups G-g)(pw_channels G-n+2)ltac:(assumption)ltac:(lia)ltac:(lia)));lia).
 assert(Hword:pw_input_map_valid F)by(match goal with Hv:pw_program_storage F W G |- _ =>pose proof Hv as H;unfold pw_program_storage,pw_call_inputs in H;tauto end).
 replace(pw_depth G*4)with(4*pw_depth G)in *by ring.
 rewrite ?Z.sub_diag in *.
 entailer!.
 rewrite c17_pair_progress_zero.
 rewrite c17_neon_null_store.
 rewrite c17_pair_header with(W:=W)by(assumption||lia).
 unfold pw_header_run.
 replace(2*((pw_channels G-n)/2))with(pw_channels G-n)by lia.
 destruct(Z.eqb_spec(pw_bias_at G(pw_groups G-g)(pw_channels G-n))0);[reflexivity|lia].
 all: replace(pw_tile_output G(pw_groups G-g)((pw_channels G-n)/2)+2*4+0*4)with(pw_tile_output G(pw_groups G-g)((pw_channels G-n)/2)+8)by ring;exact Hcap1. Qed.
Print Assumptions proof_of_test_neon_entail_wit_2_2.
