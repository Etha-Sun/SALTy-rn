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

Lemma c18_local_field : forall x tag fld,
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of (LE_var x))) (FET_alias tag)) fld)) =
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var x)) fld)).
Proof.
 intros. apply eval_addr_expr_congr. apply RE_addr_of_congr.
 apply LE_arrow_field_congr; [apply eval_addr | reflexivity].
Qed.

Lemma c18_undef_split : forall p n m,
 0 <= m <= n -> CharArray.undef_full p n |--
 CharArray.undef_full p m ** CharArray.undef_full (p+m) (n-m).
Proof.
 intros p n m H.
 pose proof (CharArray.undef_full_split_to_undef_full p m n H) as S.
 cbn [StoreCharAsElement.sizeA sizeof_front_end_type] in S.
 rewrite ?Z.mul_1_r in S. exact S.
Qed.
Ltac c18_array_close :=
 match goal with
 | |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?q ?m ** CharArray.undef_full ?r ?u =>
   replace q with p by lia; replace r with (p+m) by lia; replace u with (n-m) by lia;
   apply c18_undef_split; lia
 end.
Ltac c18_full_undef :=
 match goal with
 | |- ?LH |-- ?RH => match RH with context [UCharArray.undef_full ?p ?n] =>
      match LH with context [UCharArray.full p n ?v] => sep_apply (UCharArray.full_to_undef_full p n v) end end
 end.
