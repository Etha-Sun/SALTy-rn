(* Initial progress and floating observation are derived, not assumed. *)
From Coq Require Import ZArith List Bool Lia.
Require Coq.Logic.FunctionalExtensionality.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Actual Require Import ControlFacts.
From C04Width Require Import WidthModel.
Local Open Scope Z_scope.
Lemma fp_related_refl : forall x, fp_related x x.
Proof.
 intros x; destruct x as [b|b|b pl Hpl|b m e Hb].
 - left; destruct b; reflexivity.
 - left; destruct b; reflexivity.
 - right; split; reflexivity.
 - left; unfold fp32_eq,fp32_compare.
   rewrite Binary.Bcompare_correct by reflexivity.
   f_equal; apply Raux.Rcompare_Eq; reflexivity.
Qed.
Lemma state_related_refl : forall O, state_related O O.
Proof. intros O p; destruct (O p); [apply fp_related_refl|exact I]. Qed.
Lemma written_no_rows : forall output hs cs cn start finish ow p,
 finish<=start -> written output hs cs cn start finish ow p=false.
Proof.
 intros; unfold written.
 destruct (Z.leb_spec start ((p-output) mod cs/hs));
 destruct (Z.ltb_spec ((p-output) mod cs/hs) finish); try lia;
 repeat rewrite Bool.andb_false_r; reflexivity.
Qed.
Lemma final_no_rows : forall pixel O output hs cs cn start finish ow,
 finish<=start -> final_state pixel O output hs cs cn start finish ow=O.
Proof.
 intros; apply FunctionalExtensionality.functional_extensionality; intro p; unfold final_state.
 destruct (Z.leb_spec start ((p-output) mod cs/hs));
 destruct (Z.ltb_spec ((p-output) mod cs/hs) finish); try lia;
 repeat rewrite Bool.andb_false_r; reflexivity.
Qed.
Lemma progress_initial : forall F O input zero weights output h n top cn hs cs start finish lo hi,
 0<=cn -> c04_progress F O O input zero weights output h n top cn hs cs start finish start 0 lo hi.
Proof.
 intros; unfold c04_progress.
 rewrite Z.min_l by lia.
 rewrite final_no_channels.
 unfold named_A. rewrite final_no_rows by lia.
 apply state_related_refl.
Qed.
Lemma prefix_self : forall O output hs cs cn start finish y done ow,
 prefix_frame O O output hs cs cn start finish y done ow.
Proof. intros; intros p Hp; reflexivity. Qed.
Print Assumptions fp_related_refl.
Print Assumptions state_related_refl.
Print Assumptions written_no_rows.
Print Assumptions final_no_rows.
Print Assumptions progress_initial.
Print Assumptions prefix_self.
