From Coq Require Import ZArith List Lia Ring Bool.
From SimpleC.SL Require Import SeparationLogic.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From NeonLib Require Import NeonLibFacts NeonLibV161Facts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
From C17Neon Require Import kernel_goal NeonMatchFacts.
From C17One Require Import NeonOneStep.
From C17Step Require Import NeonStepFacts.
From AUXLib Require Import int_auto.
From C17Phase Require Import PhaseFacts.
From C17Inner Require Import InnerGeometry.
From C17Word Require Import WordFacts.
From C17Initial Require Import InitialFacts.
Ltac c17_open_initial :=
 repeat match goal with H:context[c17_initial_params] |- _ =>
 unfold c17_initial_params in H;
 destruct H as [? [? [? [? [? [? [? [? [? ?]]]]]]]]]
 end;
 try unfold c17_initial_params.
Ltac c17_resource_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;poly_store_unfold;Rename pre_process_pure.
Ltac c17_arithmetic_pre :=
 try Unfold;match goal with|-_\/_=>left|_=>idtac end;
 intros;c17_open_initial;poly_store_unfold;Rename pre_process_pure.
Lemma proof_of_test_neon_entail_wit_5_1 : test_neon_entail_wit_5_1.
Proof. unfold test_neon_entail_wit_5_1. right. intros. c17_open_initial.
 cbn[sizeof_front_end_type sizeof_front_end_type_of_ptr_size]in *. subst.
 rewrite !zdiv_equiv in * by lia.
 assert(Hword:pw_input_map_valid F)by(match goal with Hv:pw_program_storage F W G |- _=>let Hcopy:=fresh "Storage"in pose proof Hv as Hcopy;unfold pw_program_storage,pw_call_inputs in Hcopy;tauto end).
 pose proof(c17_current_tile(pw_channels G)n_3 ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;assumption))as[Ht Htile].
 rewrite zdiv_equiv in Ht,Htile by lia.
 pose proof(pw_tile_pair_pre F W G(pw_groups G-g_3)((pw_channels G-n_3)/2)ltac:(assumption)ltac:(lia)Ht ltac:(lia))as Hp.
 pose proof(c17_pair_inner F W(pw_tile_weight G(pw_groups G-g_3)((pw_channels G-n_3)/2))
 (pw_tile_weight G(pw_groups G-g_3)((pw_channels G-n_3)/2)+4*pw_depth G)
 (pw_tile_output G(pw_groups G-g_3)((pw_channels G-n_3)/2)+8)(pw_depth G)(pw_depth G-(k_2-1))Hp ltac:(lia))as[Ha[Hb Hspan]].
 replace(pw_depth G-(pw_depth G-(k_2-1)))with(k_2-1)in *by ring.
 pose proof(c17_span_caps W(pw_tile_output G(pw_groups G-g_3)((pw_channels G-n_3)/2)+8+8*(pw_depth G-(k_2-1)))(k_2-1)Hspan)as[Hcap0[Hcap1 Hcap2]].

 repeat match goal with |-context[(?p+1*4)+((-1)*4)]=>replace((p+1*4)+((-1)*4))with p by ring end.
 entailer!.
 { unfold c17_pair_progress.
   rewrite Z.add_0_r.
   rewrite c17_neon_one_step by(assumption||lia).
   replace(pw_depth G-k_2+1)with(pw_depth G-(k_2-1))by ring;reflexivity. }
 all: multimatch goal with
 | H:pw_window ?f ?b ?n |- pw_window ?f ?a ?n =>solve[replace a with b by ring;exact H]
 | H:c17_store_cap ?w ?b ?n ?i ?c |- c17_store_cap ?w ?a ?n ?i ?c =>solve[replace a with b by ring;exact H]
 end.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_5_1.
