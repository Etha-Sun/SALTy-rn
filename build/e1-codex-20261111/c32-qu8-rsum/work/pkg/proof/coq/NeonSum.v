From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C32 Require Import Reduction.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma uchar_bounds_rec : forall L x lo hi,
  store_array_rec StoreUCharAsElement.storeA x lo hi L |-- “rs_bound 255 L”.
Proof.
 intros L; induction L as [|a L IH]; intros x lo hi; cbn [store_array_rec].
 - entailer!; constructor.
 - prop_apply (IH x (lo+1) hi). Intros.
   unfold StoreUCharAsElement.storeA.
   prop_apply store_uchar_range. Intros.
   entailer!; unfold rs_bound in *; constructor; assumption || lia.
Qed.
Lemma uchar_bounds : forall p n L, UCharArray.full p n L |-- “rs_bound 255 L”.
Proof. intros; unfold UCharArray.full, store_array; apply uchar_bounds_rec. Qed.

Ltac rs_shape_contra :=
 rewrite ?Zlength_correct in *; cbn [List.length] in *; lia.
Ltac rs_unroll L k :=
 lazymatch k with
 | O => let x := fresh "a" in let xs := fresh "xs" in
        destruct L as [|x xs]; [|rs_shape_contra]
 | S ?j => let x := fresh "a" in let xs := fresh "xs" in
           destruct L as [|x xs]; [rs_shape_contra|rs_unroll xs j]
 end.
Ltac rs_forall := repeat match goal with H : Forall _ (_::_) |- _ => inversion H; clear H; subst end.
Lemma neon_pair8_sum : forall W V k,
 Zlength W=8 -> Zlength V=16 -> 0<=k<128 -> rs_bound (510*k) W -> rs_bound 255 V ->
 rs_bound (510*(k+1)) (n_vpadalq_u8 W V) /\
 rs_sum(n_vpadalq_u8 W V)=rs_sum W+rs_sum V.
Proof.
 intros W V k HW HV Hk HB HC.
 rs_unroll W 8%nat; rs_unroll V 16%nat.
 unfold rs_bound in *; rs_forall.
 remember (510*(k+1)) as lim eqn:E_lim.
 unfold n_vpadalq_u8,ngen,lane,Znth,rs_sum;
 change (Zseq 0 (Z.to_nat 8)) with ([0;1;2;3;4;5;6;7]); cbn; cbv [Pos.to_nat Pos.iter_op Nat.add Nat.mul].
 unfold w16, M16; repeat rewrite Z.mod_small by lia.
 split; [apply Forall_forall; intros x Hx; simpl in Hx; intuition subst; lia|lia].
Qed.

Lemma neon_pair16_sum : forall C W,
 Zlength C=4 -> Zlength W=8 ->
 rs_mod(rs_sum(n_vpadalq_u16 C W))=rs_mod(rs_sum C+rs_sum W).
Proof.
 intros C W HC HW;rs_unroll C 4%nat;rs_unroll W 8%nat.
 change (rs_mod(rs_sum(map rs_mod [a+a3+a4;a0+a5+a6;a1+a7+a8;a2+a9+a10])) =
 rs_mod(rs_sum [a;a0;a1;a2]+rs_sum [a3;a4;a5;a6;a7;a8;a9;a10])).
 rewrite rs_sum_mod;unfold rs_sum;cbn;f_equal;ring.
Qed.
Lemma neon_reduce_sum : forall C, Zlength C=4 -> n_vaddvq_u32 C=rs_mod(rs_sum C).
Proof. intros C HC;rs_unroll C 4%nat;unfold n_vaddvq_u32,w32,M32,rs_mod,rs_sum;cbn;f_equal;ring. Qed.
Print Assumptions uchar_bounds.
Print Assumptions neon_pair8_sum.
Print Assumptions neon_pair16_sum.
Print Assumptions neon_reduce_sum.

Lemma neon_load16_id : forall V, Zlength V=16 -> rs_bound 255 V -> n_vld1q_u8 V=V.
Proof.
 intros V HV HB;apply rs_list_ext.
 - unfold n_vld1q_u8,n_vld1q_s8;rewrite Zlength_ngen by lia;lia.
 - intros j Hj;unfold n_vld1q_u8,n_vld1q_s8 in *;rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen by lia;unfold w8,M8;apply Z.mod_small;pose proof (rs_bound_nth 255 V j HB ltac:(lia));lia.
Qed.
Lemma neon_load_window : forall A i,
 0<=i -> i+16<=Zlength A -> rs_bound 255 A ->
 n_vld1q_u8(win_get i 16 A)=rs_win i 16 A.
Proof.
 intros;unfold win_get;rewrite <- rs_win_sublist by lia.
 apply neon_load16_id;[apply rs_win_length;lia|apply rs_bound_win;assumption].
Qed.

Lemma neon_mask_sum : forall V n,
 Zlength V=16 -> rs_bound 255 V -> 0<=n<=16 ->
 rs_bound 255 (n_vmulq_u8 V (n_vld1q_u8(win_get (16-n) 16 rs_mask))) /\
 rs_sum(n_vmulq_u8 V (n_vld1q_u8(win_get (16-n) 16 rs_mask)))=rs_sum(firstn(Z.to_nat n)V).
Proof.
 intros V n HV HB Hn;rs_unroll V 16%nat.
 unfold rs_bound in *;rs_forall.
 assert (Cases : n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8 \/ n=9 \/ n=10 \/ n=11 \/ n=12 \/ n=13 \/ n=14 \/ n=15 \/ n=16) by lia.
 repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst n.
 all: match goal with |- context[n_vld1q_u8 ?T] =>
   let m := eval vm_compute in (n_vld1q_u8 T) in change (n_vld1q_u8 T) with m end.
 all: unfold n_vmulq_u8,map2,ngen,lane,Znth,rs_sum.
 all: change (Zseq 0 (Z.to_nat 16)) with ([0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15]).
 all: cbn; cbv [Pos.to_nat Pos.iter_op Nat.add]; cbn.
 all: unfold w8,M8; rewrite ?Z.mul_1_r, ?Z.mul_0_r; repeat rewrite Z.mod_small by lia.
 all: split; [apply Forall_forall; intros x Hx; simpl in Hx; intuition subst; lia|lia].
Qed.
Print Assumptions neon_mask_sum.

Lemma neon_load_step : forall A i W k,
 0<=i -> i+16<=Zlength A -> rs_bound 255 A ->
 Zlength W=8 -> 0<=k<128 -> rs_bound (510*k) W ->
 rs_bound (510*(k+1)) (n_vpadalq_u8 W (n_vld1q_u8(win_get i 16 A))) /\
 rs_sum(n_vpadalq_u8 W (n_vld1q_u8(win_get i 16 A)))=rs_sum W+rs_sum(rs_win i 16 A).
Proof.
 intros;rewrite neon_load_window by assumption.
 apply neon_pair8_sum;auto;[apply rs_win_length;lia|apply rs_bound_win;assumption].
Qed.
Lemma neon_tail_step : forall A i n W k,
 0<=i -> i+16<=Zlength A -> rs_bound 255 A -> 0<=n<=16 ->
 Zlength W=8 -> 0<=k<128 -> rs_bound (510*k) W ->
 rs_bound (510*(k+1)) (n_vpadalq_u8 W (n_vmulq_u8 (n_vld1q_u8(win_get i 16 A)) (n_vld1q_u8(win_get(16-n)16 rs_mask)))) /\
 rs_sum(n_vpadalq_u8 W (n_vmulq_u8 (n_vld1q_u8(win_get i 16 A)) (n_vld1q_u8(win_get(16-n)16 rs_mask))))=rs_sum W+rs_sum(rs_win i n A).
Proof.
 intros A i n W k Hi HL HA Hn HW Hk HB.
 rewrite neon_load_window by assumption.
 pose proof (neon_mask_sum (rs_win i 16 A) n (rs_win_length A i 16 Hi ltac:(lia) HL) (rs_bound_win 255 A i 16 HA) Hn) as [HM HS].
 pose proof (neon_pair8_sum W (n_vmulq_u8 (rs_win i 16 A) (n_vld1q_u8(win_get(16-n)16 rs_mask))) k HW) as H.
 assert (HV:Zlength(n_vmulq_u8 (rs_win i 16 A) (n_vld1q_u8(win_get(16-n)16 rs_mask)))=16).
 { unfold n_vmulq_u8,map2;apply Zlength_ngen;lia. }
 specialize (H HV Hk HB HM);destruct H as [Hbound Hsum].
 rewrite HS,rs_win_short in Hsum by assumption;split;assumption.
Qed.
Lemma neon_zero16_bound : rs_bound 0 (n_vmovq_n_u16 0).
Proof. change (rs_bound 0 [0;0;0;0;0;0;0;0]);unfold rs_bound;repeat constructor;lia. Qed.
Lemma neon_zero16_sum : rs_sum(n_vmovq_n_u16 0)=0.
Proof. reflexivity. Qed.
Lemma neon_zero16_length : Zlength(n_vmovq_n_u16 0)=8.
Proof. reflexivity. Qed.
Lemma neon_zero32_sum : rs_sum(n_vmovq_n_u32 0)=0.
Proof. reflexivity. Qed.
Lemma neon_zero32_length : Zlength(n_vmovq_n_u32 0)=4.
Proof. reflexivity. Qed.
Lemma neon_pair8_length : forall A B, Zlength(n_vpadalq_u8 A B)=8.
Proof. intros;unfold n_vpadalq_u8;apply Zlength_ngen;lia. Qed.
Lemma neon_pair16_length : forall A B, Zlength(n_vpadalq_u16 A B)=4.
Proof. intros;unfold n_vpadalq_u16;apply Zlength_ngen;lia. Qed.
