From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17Step Require Import NeonStepFacts.
From AUXLib Require Import int_auto.
From C17Phase Require Import PhaseFacts.
From C17Inner Require Import InnerGeometry.
From C17Word Require Import WordFacts.
From C17Odd Require Import OddGeometry.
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
Lemma proof_of_test_neon_entail_wit_9_2 : test_neon_entail_wit_9_2.
Proof. unfold test_neon_entail_wit_9_2. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 assert(n=1)by lia;subst n.
 rewrite !zdiv_equiv in *by lia.
 pose proof(c17_current_tile(pw_channels G)1 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Htile].
 rewrite zdiv_equiv in Ht,Htile by lia.
 pose proof(pw_tile_odd_pre F W G(pw_groups G-g)((pw_channels G-1)/2)ltac:(assumption)ltac:(lia)Ht ltac:(lia))as Hp.
 pose proof(c17_odd_inner F W(pw_tile_weight G(pw_groups G-g)((pw_channels G-1)/2))
 (pw_tile_output G(pw_groups G-g)((pw_channels G-1)/2)+8)(pw_depth G)1 Hp ltac:(lia))as[Ha Hspan].
 pose proof(c17_span_caps W(pw_tile_output G(pw_groups G-g)((pw_channels G-1)/2)+8+8*1)(pw_depth G-1)Hspan)as[Hcap0[Hcap1 Hcap2]].
 assert(Hbase:pw_bias G=0)by(apply(proj1(pw_bias_at_null_iff F W G(pw_groups G-g)(pw_channels G-1)ltac:(assumption)ltac:(lia)ltac:(lia)));lia).
 assert(Hnext:pw_bias_at G(pw_groups G-g)(pw_channels G-1+1)=0)by(apply(proj2(pw_bias_at_null_iff F W G(pw_groups G-g)(pw_channels G-1+1)ltac:(assumption)ltac:(lia)ltac:(lia)));lia).
 entailer!.
 { replace(pw_depth G-(pw_depth G-1))with 1 by ring.
   rewrite c17_neon_null_store.
   unfold c17_odd_progress.
   unfold pw_odd_run. change (Z.to_nat 1)with 1%nat. cbn[pw_odd_run_nat].
   rewrite c17_odd_header with(W:=W)by(assumption||lia).
   unfold pw_header_run,pw_header.
   replace(2*((pw_channels G-1)/2))with(pw_channels G-1)by lia.
   destruct(Z.eqb_spec(pw_bias_at G(pw_groups G-g)(pw_channels G-1))0);[|lia].
   cbn. rewrite ?Z.mul_0_r,?Z.add_0_r. reflexivity. }
 all: multimatch goal with
 | H:pw_window ?f ?b ?n |- pw_window ?f ?a ?n =>solve[replace a with b by ring;exact H]
 | H:c17_store_cap ?w ?b ?n ?i ?c |- c17_store_cap ?w ?a ?n ?i ?c =>solve[replace a with b by ring;exact H]
 end.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_9_2.
