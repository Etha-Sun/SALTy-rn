From Coq Require Import ZArith Lia List.
From VektoRvv Require Import RvvModel.
Require Import C005Bounds.
Import ListNotations.
Local Open Scope Z_scope.
Lemma read_byte_exact : forall x, -128<=x<=127 -> s8(u8 x)=x.
Proof.
 intros x H; unfold s8,u8; rewrite Z.mod_mod by lia.
 destruct (Z_lt_dec x 0).
 - assert(E:x mod 256=x+256).
   { rewrite <- (Z.mod_add x 1 256) by lia; apply Z.mod_small;lia. }
   rewrite E; destruct (x+256 <? 128) eqn:C; [apply Z.ltb_lt in C;lia|lia].
 - rewrite Z.mod_small by lia; destruct(x <? 128)eqn:C;[reflexivity|apply Z.ltb_ge in C;lia].
Qed.
Definition batch16 xs := fold_left (fun a x => u16(a+s8(u8 x))) xs 0.
Lemma batch16_acc : forall xs a, byte_values xs ->
 fold_left (fun a x => u16(a+s8(u8 x))) xs (u16 a) = u16(a+sumz xs).
Proof.
 induction xs as [|x xs IH]; intros a H.
 - simpl; f_equal; unfold sumz; simpl;lia.
 - inversion H as [|? ? Hx Hxs]; subst; simpl.
   rewrite read_byte_exact by exact Hx.
   replace (u16(u16 a+x)) with (u16(a+x)) by (unfold u16;rewrite Zplus_mod_idemp_l;reflexivity).
   rewrite IH by exact Hxs.
   unfold sumz; simpl; f_equal;lia.
Qed.
Lemma batch16_value : forall xs, byte_values xs ->
 batch16 xs=u16(sumz xs).
Proof.
 intros xs H; unfold batch16.
 change 0 with (u16 0) at 1.
 rewrite batch16_acc by exact H; f_equal;lia.
Qed.
Definition batch_ok xs := byte_values xs /\ Z.of_nat(length xs)<=240.
Lemma batch16_decode : forall xs, batch_ok xs -> s16(batch16 xs)=sumz xs.
Proof.
 intros xs [H Hlen];rewrite batch16_value by exact H.
 apply s16_u16_small; pose proof(batch16_safe xs H ltac:(lia));lia.
Qed.
Definition batch32 blocks a := fold_left (fun acc xs => rv_wadd32_16 acc (batch16 xs)) blocks (u32 a).
Lemma batch32_acc : forall blocks a, Forall batch_ok blocks ->
 batch32 blocks a=u32(a+sumz(concat blocks)).
Proof.
 induction blocks as [|xs blocks IH];intros a H.
 - unfold batch32; simpl;f_equal; unfold sumz;simpl;lia.
 - inversion H as [|? ? Hx Hb];subst.
   unfold batch32; simpl.
   unfold rv_wadd32_16.
   rewrite batch16_decode by exact Hx.
   replace (u32(u32 a+sumz xs)) with (u32(a+sumz xs)) by
     (unfold u32;rewrite Zplus_mod_idemp_l;reflexivity).
   change (batch32 blocks (a+sumz xs) = u32(a+sumz(xs++concat blocks))).
   rewrite IH by exact Hb.
   rewrite sumz_app;f_equal;lia.
Qed.
Lemma read_output_exact : forall x, -2147483648<=x<=2147483647 -> s32(u32 x)=x.
Proof.
 intros x H;unfold s32,u32;rewrite Z.mod_mod by lia.
 destruct(Z_lt_dec x 0).
 - assert(E:x mod 4294967296=x+4294967296).
   { rewrite <- (Z.mod_add x 1 4294967296) by lia;apply Z.mod_small;lia. }
   rewrite E;destruct(x+4294967296 <? 2147483648)eqn:C;[apply Z.ltb_lt in C;lia|lia].
 - rewrite Z.mod_small by lia;destruct(x <? 2147483648)eqn:C;[reflexivity|apply Z.ltb_ge in C;lia].
Qed.
Theorem rvv_lane_C005 : forall blocks init rows,
 Forall batch_ok blocks -> byte_values(concat blocks) ->
 Z.of_nat(length(concat blocks))<=rows -> 0<=rows<=16777216 ->
 -2147483648<=init-128*rows -> init+127*rows<=2147483647 ->
 s32(rv_add32 (u32 init) (batch32 blocks 0))=init+sumz(concat blocks).
Proof.
 intros blocks init rows Hb Hv Hlen Hr Hlo Hhi.
 rewrite batch32_acc by exact Hb.
 unfold rv_add32,u32 at 1.
 change ((s32 ((u32 init + u32 (0+sumz(concat blocks))) mod 4294967296)) = init+sumz(concat blocks)).
 unfold u32; rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r.
 change (s32(u32(init+(0+sumz(concat blocks)))) = init+sumz(concat blocks)).
 replace (init+(0+sumz(concat blocks))) with (init+sumz(concat blocks)) by lia.
 apply read_output_exact.
 pose proof(C005_any_prefix (concat blocks) rows init Hv Hlen Hr Hlo Hhi);lia.
Qed.
Print Assumptions read_byte_exact.
Print Assumptions batch16_decode.
Print Assumptions batch32_acc.
Print Assumptions rvv_lane_C005.
