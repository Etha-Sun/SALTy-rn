From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonV174Facts.
From Qs8Rsum Require Import Model Math.
Import ListNotations.
Local Open Scope Z_scope.
Lemma rs_list4 : forall A:list Z, Zlength A=4 -> exists a0 a1 a2 a3, A=[a0;a1;a2;a3].
Proof.
 intros A H.
 destruct A as [|a0 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a1 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a2 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a3 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A; [repeat eexists; reflexivity|].
 rewrite !Zlength_cons in H; pose proof (Zlength_nonneg A); lia.
Qed.
Lemma rs_list8 : forall A:list Z, Zlength A=8 -> exists a0 a1 a2 a3 a4 a5 a6 a7, A=[a0;a1;a2;a3;a4;a5;a6;a7].
Proof.
 intros A H.
 destruct A as [|a0 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a1 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a2 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a3 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a4 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a5 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a6 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a7 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A; [repeat eexists; reflexivity|].
 rewrite !Zlength_cons in H; pose proof (Zlength_nonneg A); lia.
Qed.
Lemma rs_list16 : forall A:list Z, Zlength A=16 -> exists a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15, A=[a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15].
Proof.
 intros A H.
 destruct A as [|a0 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a1 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a2 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a3 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a4 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a5 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a6 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a7 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a8 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a9 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a10 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a11 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a12 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a13 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a14 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A as [|a15 A]; [rewrite ?Zlength_cons, ?Zlength_nil in H; lia|].
 destruct A; [repeat eexists; reflexivity|].
 rewrite !Zlength_cons in H; pose proof (Zlength_nonneg A); lia.
Qed.
Local Opaque s8 s16 w8 w16.
Lemma rs_pair_accumulate : forall k A B,
 0<=k<128 -> Zlength A=8 -> Zlength B=16 ->
 Forall (fun a=>0<=a<65536) A ->
 Forall (fun b=>-128<=b<=127) B ->
 Forall (fun a=>-256*k<=s16 a<=254*k) A ->
 rs_sum(map s16(n_vpadalq_s8 A(n_vld1q_s8 B)))=rs_sum(map s16 A)+rs_sum B /\
 Forall(fun a=>-256*(k+1)<=s16 a<=254*(k+1))(n_vpadalq_s8 A(n_vld1q_s8 B)).
Proof.
 intros k A B Hk HA HB HU HBnd HAcc.
 destruct (rs_list8 A HA) as (a0&a1&a2&a3&a4&a5&a6&a7&EA); subst A.
 destruct (rs_list16 B HB) as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&EB); subst B.
 repeat match goal with H:Forall _ (_::_) |- _ => inversion H; clear H; subst end.
 change (rs_sum(map s16 [w16(a0+s8(w8 b0)+s8(w8 b1));w16(a1+s8(w8 b2)+s8(w8 b3));w16(a2+s8(w8 b4)+s8(w8 b5));w16(a3+s8(w8 b6)+s8(w8 b7));w16(a4+s8(w8 b8)+s8(w8 b9));w16(a5+s8(w8 b10)+s8(w8 b11));w16(a6+s8(w8 b12)+s8(w8 b13));w16(a7+s8(w8 b14)+s8(w8 b15))])=rs_sum(map s16 [a0;a1;a2;a3;a4;a5;a6;a7])+rs_sum [b0;b1;b2;b3;b4;b5;b6;b7;b8;b9;b10;b11;b12;b13;b14;b15] /\
 Forall(fun a=>-256*(k+1)<=s16 a<=254*(k+1))[w16(a0+s8(w8 b0)+s8(w8 b1));w16(a1+s8(w8 b2)+s8(w8 b3));w16(a2+s8(w8 b4)+s8(w8 b5));w16(a3+s8(w8 b6)+s8(w8 b7));w16(a4+s8(w8 b8)+s8(w8 b9));w16(a5+s8(w8 b10)+s8(w8 b11));w16(a6+s8(w8 b12)+s8(w8 b13));w16(a7+s8(w8 b14)+s8(w8 b15))]).
 unfold rs_sum; cbn [map fold_right].
 repeat rewrite s8_w8 by lia.
 split.
 - repeat rewrite rs_pair16_plain by lia. lia.
 - repeat constructor; repeat rewrite rs_pair16_plain by lia; lia.
Qed.
Print Assumptions rs_pair_accumulate.
Lemma rs_pair_drain : forall W A,
 Zlength W=4 -> Zlength A=8 ->
 w32(rs_sum(n_vpadalq_s16 W A))=w32(rs_sum W+rs_sum(map s16 A)).
Proof.
 intros W A HW HA.
 destruct (rs_list4 W HW) as(w0&w1&w2&w3&->).
 destruct (rs_list8 A HA) as(a0&a1&a2&a3&a4&a5&a6&a7&->).
 change (w32(rs_sum(map w32
 [w0+s16 a0+s16 a1;w1+s16 a2+s16 a3;w2+s16 a4+s16 a5;w3+s16 a6+s16 a7]))=
 w32(rs_sum [w0;w1;w2;w3]+rs_sum(map s16 [a0;a1;a2;a3;a4;a5;a6;a7]))).
 rewrite rs_w32_sum_map. f_equal. unfold rs_sum; cbn [map fold_right]; lia.
Qed.
Lemma rs_prefix_chunk : forall L start len,
 0<=start -> 0<=len -> start+len<=Zlength L ->
 rs_prefix L(start+len)=rs_prefix L start+rs_sum(sublist start(start+len)L).
Proof.
 intros; unfold rs_prefix.
 rewrite (sublist_split 0 (start+len) start L) by lia.
 apply rs_sum_app.
Qed.
Lemma rs_drain_wide : forall L start len W A,
 0<=start -> 0<=len -> start+len<=Zlength L ->
 rs_wide L start W -> rs_narrow L start len A ->
 rs_wide L (start+len) (n_vpadalq_s16 W A).
Proof.
 intros L start len W A Hs Hl Hend [HW Hsum] [HA [Hn Hb]].
 split; [apply len_vpadalq_s16|].
 rewrite rs_pair_drain by assumption. rewrite Hn.
 rewrite rs_prefix_chunk by assumption.
 unfold w32 in *; rewrite Z.add_mod by lia; rewrite Hsum.
 rewrite <- Z.add_mod by lia; reflexivity.
Qed.
Print Assumptions rs_pair_drain.
Print Assumptions rs_drain_wide.
Lemma rs_div16_by8 : forall k, (16*k)/8=2*k.
Proof. intros; replace (16*k) with ((2*k)*8) by ring; rewrite Z.div_mul by lia; reflexivity. Qed.
Lemma rs_vpadal_range : forall A B,
 Forall(fun x=>0<=x<65536)(n_vpadalq_s8 A B).
Proof.
 intros; unfold n_vpadalq_s8,ngen.
 apply Forall_forall; intros x H.
 apply in_map_iff in H; destruct H as [j [E H]]; subst x.
 apply w16_range.
Qed.
Lemma rs_narrow_step : forall L start k A,
 0<=start -> 0<=k<128 -> start+16*(k+1)<=Zlength L ->
 Forall(fun x=>-128<=x<=127)L -> Forall(fun a=>0<=a<65536)A ->
 rs_narrow L start (16*k) A ->
 rs_narrow L start (16*(k+1))
 (n_vpadalq_s8 A (n_vld1q_s8(win_get(start+16*k)16 L))).
Proof.
 intros L start k A Hs Hk Hend HL HU [HA [Hsum [Hb Hraw]]].
 rewrite rs_div16_by8 in Hb.
 replace (-16*(16*k)) with (-256*k) in Hb by ring.
 replace (127*(2*k)) with (254*k) in Hb by ring.
 assert (HB:Zlength(win_get(start+16*k)16 L)=16).
 { unfold win_get; rewrite Zlength_sublist by (split; lia); lia. }
 assert (HBB:Forall(fun x=>-128<=x<=127)(win_get(start+16*k)16 L)).
 { unfold win_get; apply rs_Forall_sublist; assumption. }
 destruct (rs_pair_accumulate k A (win_get(start+16*k)16 L) Hk HA HB HU HBB Hb) as [E F].
 split; [apply len_vpadalq_s8|]. split.
 - rewrite E, Hsum. unfold win_get.
   replace (start+16*(k+1)) with (start+16*k+16) by ring.
   rewrite (sublist_split start (start+16*k+16) (start+16*k) L) by lia.
   rewrite rs_sum_app; reflexivity.
 - rewrite rs_div16_by8.
   replace (-16*(16*(k+1))) with (-256*(k+1)) by ring.
   replace (127*(2*(k+1))) with (254*(k+1)) by ring.
   split; [exact F|apply rs_vpadal_range].
Qed.
Print Assumptions rs_narrow_step.

Local Transparent w8.
Lemma rs_mask_load : forall B r,
 Zlength B=16 -> 0<=r<=16 ->
 n_vmulq_s8 (n_vld1q_s8 B) (n_vld1q_s8(win_get(16-r)16 rs_mask))=
 n_vld1q_s8(firstn(Z.to_nat r)B ++ repeat 0 (Z.to_nat(16-r))).
Proof.
 intros B r HB Hr.
 destruct (rs_list16 B HB) as(b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&b12&b13&b14&b15&->).
 destruct (Z.eq_dec r 0) as [E|N0].
 { subst r.
   change ([w8(w8 b0*0);w8(w8 b1*0);w8(w8 b2*0);w8(w8 b3*0);w8(w8 b4*0);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 1) as [E|N1].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*0);w8(w8 b2*0);w8(w8 b3*0);w8(w8 b4*0);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 2) as [E|N2].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*0);w8(w8 b3*0);w8(w8 b4*0);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;0;0;0;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 3) as [E|N3].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*0);w8(w8 b4*0);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;0;0;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 4) as [E|N4].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*0);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;0;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 5) as [E|N5].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*0);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;0;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 6) as [E|N6].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*0);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;0;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 7) as [E|N7].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*0);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;0;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 8) as [E|N8].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*0);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;0;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 9) as [E|N9].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*0);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;0;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 10) as [E|N10].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*0);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;0;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 11) as [E|N11].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*0);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;0;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 12) as [E|N12].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*1);w8(w8 b12*0);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;w8 b11;0;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 13) as [E|N13].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*1);w8(w8 b12*1);w8(w8 b13*0);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;w8 b11;w8 b12;0;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 14) as [E|N14].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*1);w8(w8 b12*1);w8(w8 b13*1);w8(w8 b14*0);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;w8 b11;w8 b12;w8 b13;0;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 15) as [E|N15].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*1);w8(w8 b12*1);w8(w8 b13*1);w8(w8 b14*1);w8(w8 b15*0)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;w8 b11;w8 b12;w8 b13;w8 b14;0]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 destruct (Z.eq_dec r 16) as [E|N16].
 { subst r.
   change ([w8(w8 b0*1);w8(w8 b1*1);w8(w8 b2*1);w8(w8 b3*1);w8(w8 b4*1);w8(w8 b5*1);w8(w8 b6*1);w8(w8 b7*1);w8(w8 b8*1);w8(w8 b9*1);w8(w8 b10*1);w8(w8 b11*1);w8(w8 b12*1);w8(w8 b13*1);w8(w8 b14*1);w8(w8 b15*1)]=[w8 b0;w8 b1;w8 b2;w8 b3;w8 b4;w8 b5;w8 b6;w8 b7;w8 b8;w8 b9;w8 b10;w8 b11;w8 b12;w8 b13;w8 b14;w8 b15]).
   unfold w8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_mod by lia; reflexivity. }
 lia.
Qed.
Print Assumptions rs_mask_load.
Lemma rs_sum_repeat_zero : forall n, rs_sum(repeat 0 n)=0.
Proof. unfold rs_sum; induction n; cbn; lia. Qed.
Lemma rs_mask_bytes_length : forall B r,
 Zlength B=16 -> 0<=r<=16 ->
 Zlength(firstn(Z.to_nat r)B ++ repeat 0 (Z.to_nat(16-r)))=16.
Proof.
 intros B r HB Hr; rewrite Zlength_correct in HB.
 rewrite Zlength_correct, app_length, firstn_length, repeat_length.
 rewrite Nat.min_l by lia.
 rewrite <- Z2Nat.inj_add by lia.
 replace (r+(16-r)) with 16 by lia; reflexivity.
Qed.
Lemma rs_mask_bytes_Forall : forall B r,
 Forall(fun b=>-128<=b<=127)B ->
 Forall(fun b=>-128<=b<=127)(firstn(Z.to_nat r)B ++ repeat 0 (Z.to_nat(16-r))).
Proof.
 intros; apply Forall_app; split.
 - apply rs_Forall_firstn; assumption.
 - induction (Z.to_nat(16-r)); constructor; auto; lia.
Qed.
Lemma rs_firstn_window : forall (L:list Z) idx r,
 0<=idx -> 0<=r<=16 ->
 firstn(Z.to_nat r)(win_get idx 16 L)=sublist idx(idx+r)L.
Proof.
 intros; unfold win_get.
 change (sublist 0 r (sublist idx (idx+16) L)=sublist idx(idx+r)L).
 rewrite Zsublist_Zsublist by lia.
 f_equal; lia.
Qed.
Lemma rs_tail_sum : forall L start k r A,
 0<=start -> 0<=k<128 -> 0<=r<=16 -> start+16*k+16<=Zlength L ->
 Forall(fun x=>-128<=x<=127)L -> Forall(fun a=>0<=a<65536)A ->
 rs_narrow L start (16*k) A ->
 rs_sum(map s16(n_vpadalq_s8 A
 (n_vmulq_s8 (n_vld1q_s8(win_get(start+16*k)16 L))
 (n_vld1q_s8(win_get(16-r)16 rs_mask)))))=
 rs_sum(sublist start(start+16*k+r)L).
Proof.
 intros L start k r A Hs Hk Hr Hend HL HU [HA [Hsum [Hb Hraw]]].
 assert (HB:Zlength(win_get(start+16*k)16 L)=16).
 { unfold win_get; rewrite Zlength_sublist by (split; lia); lia. }
 rewrite rs_mask_load by assumption.
 rewrite rs_div16_by8 in Hb.
 replace (-16*(16*k)) with (-256*k) in Hb by ring.
 replace (127*(2*k)) with (254*k) in Hb by ring.
 assert (HBB:Forall(fun x=>-128<=x<=127)(win_get(start+16*k)16 L)).
 { unfold win_get; apply rs_Forall_sublist; assumption. }
 destruct (rs_pair_accumulate k A
 (firstn(Z.to_nat r)(win_get(start+16*k)16 L) ++ repeat 0 (Z.to_nat(16-r)))
 Hk HA (rs_mask_bytes_length _ _ HB Hr) HU (rs_mask_bytes_Forall _ _ HBB) Hb) as [E F].
 rewrite E, Hsum, rs_sum_app, rs_sum_repeat_zero, Z.add_0_r.
 rewrite rs_firstn_window by lia.
 rewrite (sublist_split start (start+16*k+r) (start+16*k) L) by lia.
 rewrite rs_sum_app; reflexivity.
Qed.
Print Assumptions rs_tail_sum.
Lemma rs_drain_sum : forall L start len W A,
 0<=start -> 0<=len -> start+len<=Zlength L ->
 rs_wide L start W -> Zlength A=8 ->
 rs_sum(map s16 A)=rs_sum(sublist start(start+len)L) ->
 rs_wide L (start+len) (n_vpadalq_s16 W A).
Proof.
 intros L start len W A Hs Hl Hend [HW Hsum] HA Hn.
 split; [apply len_vpadalq_s16|].
 rewrite rs_pair_drain by assumption. rewrite Hn.
 rewrite rs_prefix_chunk by assumption.
 unfold w32 in *; rewrite Z.add_mod by lia; rewrite Hsum.
 rewrite <- Z.add_mod by lia; reflexivity.
Qed.
Print Assumptions rs_drain_sum.
Lemma rs_multiple16_positive : forall n, 0<n -> n mod 16=0 -> 16<=n.
Proof. intros; pose proof(Z.div_mod n 16 ltac:(lia)); lia. Qed.
Lemma rs_narrow_step_general : forall L start len A,
 0<=start -> 0<=len<2048 -> len mod 16=0 -> start+len+16<=Zlength L ->
 Forall(fun x=>-128<=x<=127)L -> Forall(fun a=>0<=a<65536)A ->
 rs_narrow L start len A ->
 rs_narrow L start (len+16) (n_vpadalq_s8 A(n_vld1q_s8(win_get(start+len)16 L))).
Proof.
 intros L start len A Hs Hl Hm Hend HL HU HA.
 set (k:=len/16).
 assert(E:len=16*k) by (pose proof(Z.div_mod len 16 ltac:(lia)); unfold k; lia).
 assert(Hk:0<=k<128) by lia.
 rewrite E in *.
 replace (16*k+16) with (16*(k+1)) by ring.
 apply rs_narrow_step; try assumption; lia.
Qed.
Print Assumptions rs_narrow_step_general.
Lemma rs_multiple16_sub16 : forall n, n mod 16=0 -> (n-16)mod 16=0.
Proof. intros; replace(n-16)with(n+(-1)*16)by ring;rewrite Z.mod_add by lia;assumption. Qed.
Lemma rs_multiple16_complement : forall n, n mod 16=0 -> (2048-n)mod 16=0.
Proof. intros;rewrite Zminus_mod, H;reflexivity. Qed.
Lemma rs_narrow_unsigned : forall L start len A,
 rs_narrow L start len A -> Forall(fun a=>0<=a<65536)A.
Proof. unfold rs_narrow; tauto. Qed.
Lemma rs_no_tail_result : forall L n start W A,
 0<=start<=n -> 0<=n<=Zlength L -> n<=16777216 ->
 Forall(fun x=>-128<=x<=127)L ->
 rs_wide L start W -> rs_narrow L start (n-start) A ->
 n_vaddvq_s32(n_vpadalq_s16 W A)=rs_prefix L n.
Proof.
 intros L n start W A Hs Hn Hmax HL HW HA.
 apply rs_wide_result; try assumption.
 replace n with (start+(n-start)) at 1 by lia.
 apply rs_drain_wide; try assumption; lia.
Qed.
Lemma rs_tail_result : forall L n start r W A,
 0<=start<=n -> 0<r<16 -> 0<=n-start-r<2048 -> (n-start-r)mod 16=0 ->
 n+15<=Zlength L -> n<=16777216 ->
 Forall(fun x=>-128<=x<=127)L ->
 rs_wide L start W -> rs_narrow L start (n-start-r) A ->
 n_vaddvq_s32 (n_vpadalq_s16 W (n_vpadalq_s8 A (n_vmulq_s8 (n_vld1q_s8 (win_get (n-r) 16 L)) (n_vld1q_s8 (win_get (16-r) 16 rs_mask)))))=rs_prefix L n.
Proof.
 intros L n start r W A Hs Hr Hlen Hmod HLlen Hmax HL HW HA.
 set(k:=(n-start-r)/16).
 assert(E:n-start-r=16*k) by (unfold k; pose proof(Z.div_mod(n-start-r)16 ltac:(lia)); lia).
 assert(Hk:0<=k<128) by lia.
 assert(HU:Forall(fun a=>0<=a<65536)A) by (eapply rs_narrow_unsigned;eassumption).
 assert(S:rs_sum(map s16 (n_vpadalq_s8 A (n_vmulq_s8 (n_vld1q_s8 (win_get (n-r) 16 L)) (n_vld1q_s8 (win_get (16-r) 16 rs_mask)))))=rs_sum(sublist start n L)).
 { replace(n-r)with(start+16*k)by lia.
   replace n with(start+16*k+r) by lia.
   apply rs_tail_sum; try assumption; try lia.
   rewrite <-E; assumption. }
 apply rs_wide_result; try assumption; try lia.
 replace n with(start+(n-start)) at 1 by lia.
 apply rs_drain_sum; try assumption; try lia.
 - apply len_vpadalq_s8.
 - replace (start+(n-start)) with n by lia; exact S.
Qed.
Print Assumptions rs_no_tail_result.
Print Assumptions rs_tail_result.
