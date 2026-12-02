From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import KernelModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma c18_bits_eq : forall a b, RvvModel.bits32 a = RvvModel.bits32 b -> a=b.
Proof.
 intros a b H. change (NeonLib.bits32 a = NeonLib.bits32 b) in H.
 apply (f_equal NeonLib.of32) in H. now rewrite !NeonLib.of32_bits32 in H.
Qed.
Ltac c18_norm :=
 repeat rewrite ?Z.sub_diag, ?Z.add_0_r, ?Z.mul_1_r, ?sizeof_char in *;
 repeat match goal with
 | H : Zlength ?L = 0 |- _ => let E:=fresh in assert (E:L=nil) by (apply Zlength_nil_inv; exact H); subst L
 | H : RvvModel.bits32 ?x = RvvModel.bits32 ?y |- _ => apply c18_bits_eq in H
 end;
 repeat rewrite ?app_nil_r in *;
 repeat rewrite ?Zsublist_nil in * by lia;
 unfold qs8_skip_min,qs8_skip_max in *;
 repeat match goal with
 | |- context [sublist 0 ?hi ?xs] => progress (rewrite (sublist_self xs hi ltac:(lia)))
 end.
Ltac c18_basic := intros; subst; c18_norm;
 first [solve [lia] | solve [reflexivity] | solve [entailer!; c18_norm; try reflexivity; try lia]].
