From Coq Require Import ZArith Lia List.
From compcert.lib Require Import Coqlib.
From NeonLib Require Import NeonLib NeonLibFacts.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts.
Import ListNotations. Local Open Scope Z_scope.

Lemma mod_div_byte : forall B p t,
 0<p -> 0<t ->
 ((B mod(p*256*t))/p) mod 256=(B/p)mod 256.
Proof.
 intros B p t Hp Ht.
 pose proof(Z.div_mod B (p*256*t) ltac:(nia)) as HB.
 replace (B/p) with (B mod(p*256*t)/p + (t*(B/(p*256*t)))*256).
 - rewrite Z.mod_add by lia. reflexivity.
 - rewrite <- Z.div_add by lia. f_equal. nia.
Qed.

Lemma store_u32_bytes : forall V,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V ->
 n_vst1_lane_u32(n_vreinterpret_u32_s8 V)0=firstn 4 V.
Proof.
 intros V Hl Hb. apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_lane_u32,bytes_of. rewrite Zlength_ngen by lia.
   rewrite Zlength_correct,length_firstn. rewrite Zlength_correct in Hl. lia.
 - intros j Hj. unfold n_vst1_lane_u32,bytes_of in *.
   rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen by exact Hj.
   unfold n_vreinterpret_u32_s8,regcast,regsplit,NeonLib.lane.
   rewrite Znth_ngen by lia.
   replace (2^(32*0)) with 1 by reflexivity. rewrite Z.div_1_r.
   replace (2^32) with 4294967296 by reflexivity.
   assert(Hj4:j=0\/j=1\/j=2\/j=3)by lia.
   assert(Hpow:4294967296=2^(8*j)*256*2^(8*(3-j))).
   { destruct Hj4 as [-> | [-> | [-> | ->]]];reflexivity. }
   rewrite Hpow. rewrite mod_div_byte by (apply Z.pow_pos_nonneg;lia).
   change ((regbits 8 V / 2^(8*j))mod 2^8 = Znth j (firstn 4 V) 0).
   rewrite <- (regbits_lane 8 V j) by (try exact Hb;lia).
   unfold Znth. rewrite nth_firstn by lia. reflexivity.
Qed.

Lemma store_u16_bytes : forall V,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V ->
 n_vst1_lane_u16(n_vreinterpret_u16_s8 V)0=firstn 2 V.
Proof.
 intros V Hl Hb. apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_lane_u16,bytes_of. rewrite Zlength_ngen by lia.
   rewrite Zlength_correct,length_firstn. rewrite Zlength_correct in Hl. lia.
 - intros j Hj. unfold n_vst1_lane_u16,bytes_of in *.
   rewrite Zlength_ngen in Hj by lia. rewrite Znth_ngen by exact Hj.
   unfold n_vreinterpret_u16_s8,regcast,regsplit,NeonLib.lane.
   rewrite Znth_ngen by lia.
   replace (2^(16*0)) with 1 by reflexivity. rewrite Z.div_1_r.
   replace (2^16) with 65536 by reflexivity.
   assert(Hj2:j=0\/j=1)by lia.
   assert(Hpow:65536=2^(8*j)*256*2^(8*(1-j))).
   { destruct Hj2 as [-> | ->];reflexivity. }
   rewrite Hpow. rewrite mod_div_byte by (apply Z.pow_pos_nonneg;lia).
   change ((regbits 8 V / 2^(8*j))mod 2^8 = Znth j (firstn 2 V) 0).
   rewrite <- (regbits_lane 8 V j) by (try exact Hb;lia).
   unfold Znth. rewrite nth_firstn by lia. reflexivity.
Qed.
Print Assumptions store_u32_bytes.
Print Assumptions store_u16_bytes.

Definition qlr_vec(W:list Z) z pm nm o : list Z :=
 let D:=n_vsubw_s8(n_vdupq_n_s16 z)(n_vld1_s8 W) in
 n_vqmovn_s16(n_vqaddq_s16
  (n_vqrdmulhq_s16(n_vshlq_n_s16 D 7)
   (n_vbslq_s16(n_vcltq_s16 D (n_vmovq_n_s16 0))
    (n_vdupq_n_s16(-pm))(n_vdupq_n_s16(-nm))))(n_vdupq_n_s16 o)).
Lemma block_vec : forall W z pm nm o,
 qlr_neon_block W z pm nm o=n_vst1_s8(qlr_vec W z pm nm o).
Proof. reflexivity. Qed.
Lemma vec_length : forall W z pm nm o, Zlength(qlr_vec W z pm nm o)=8.
Proof. intros. unfold qlr_vec,n_vqmovn_s16,map1. apply Zlength_ngen. lia. Qed.
Lemma vec_bytes : forall W z pm nm o,
 Forall(fun x=>0<=x<256)(qlr_vec W z pm nm o).
Proof.
 intros. unfold qlr_vec,n_vqmovn_s16,map1,ngen.
 rewrite Forall_forall. intros x H. apply in_map_iff in H.
 destruct H as [j [<- Hj]]. unfold nl_qmovn_s16,w8. apply Z.mod_pos_bound. lia.
Qed.
Lemma s8_old : forall x, 0<=x<256 -> NeonLib.s8 x=signed_last_nbits x 8.
Proof.
 intros x H. rewrite <- s8_wrap_old. unfold NeonLib.w8.
 rewrite Z.mod_small by exact H. reflexivity.
Qed.
Lemma store_as_map : forall V, Zlength V=8 -> n_vst1_s8 V=map NeonLib.s8 V.
Proof.
 intros V Hl. apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_s8. rewrite Zlength_ngen by lia.
   rewrite Zlength_correct,length_map,<- Zlength_correct,Hl. reflexivity.
 - intros j Hj. unfold n_vst1_s8 in *. rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen by exact Hj. rewrite Znth_map0 by lia. reflexivity.
Qed.
Lemma signed_prefix : forall V m,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V -> qlr_signedbytes(firstn m V)=firstn m(n_vst1_s8 V).
Proof.
 intros V m Hl Hb. rewrite store_as_map by exact Hl.
 rewrite firstn_map. unfold qlr_signedbytes. apply map_ext_in.
 intros x Hx. symmetry. apply s8_old. rewrite Forall_forall in Hb.
 apply Hb. rewrite <- (firstn_skipn m V). apply in_or_app. left. assumption.
Qed.
Lemma signed_u32_store : forall V,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V ->
 qlr_signedbytes(n_vst1_lane_u32(n_vreinterpret_u32_s8 V)0)=firstn 4(n_vst1_s8 V).
Proof. intros. rewrite store_u32_bytes by assumption. apply signed_prefix; assumption. Qed.
Lemma signed_u16_store : forall V,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V ->
 qlr_signedbytes(n_vst1_lane_u16(n_vreinterpret_u16_s8 V)0)=firstn 2(n_vst1_s8 V).
Proof. intros. rewrite store_u16_bytes by assumption. apply signed_prefix; assumption. Qed.

Lemma store_ext_prefix : forall V d m,
 0<=d -> 0<=m -> d+m<=8 ->
 firstn(Z.to_nat m)(n_vst1_s8(n_vext_s8 V V d))=
 win_get d m (n_vst1_s8 V).
Proof.
 intros V d m Hd Hm Hdm. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite Zlength_correct,length_firstn.
   assert (Hlen:length(n_vst1_s8(n_vext_s8 V V d))=8%nat).
   { unfold n_vst1_s8. pose proof(Zlength_ngen 8 (fun j=>NeonLib.s8(NeonLib.lane j(n_vext_s8 V V d))) ltac:(lia)). rewrite Zlength_correct in H. lia. }
   rewrite Hlen.
   rewrite window_length by (try unfold n_vst1_s8;try rewrite Zlength_ngen by lia;lia).
   lia.
 - intros j Hj. assert(Hj0:0<=j<m).
   { rewrite Zlength_correct,length_firstn in Hj. lia. }
   unfold Znth at 1. rewrite nth_firstn by lia. fold (@Znth Z j (n_vst1_s8(n_vext_s8 V V d)) 0).
   unfold win_get. rewrite Znth_sublist by lia.
   unfold n_vst1_s8,n_vext_s8,NeonLib.lane.
   repeat rewrite Znth_ngen by lia.
   destruct(Z.ltb_spec0(j+d)8); [f_equal;f_equal;lia|lia].
Qed.
Print Assumptions signed_u32_store.
Print Assumptions store_ext_prefix.

Lemma ext_length : forall V d,Zlength(n_vext_s8 V V d)=8.
Proof. intros. unfold n_vext_s8. apply Zlength_ngen. lia. Qed.
Lemma ext_bytes : forall V d,
 Zlength V=8 -> Forall(fun x=>0<=x<256)V -> 0<=d<=8 ->
 Forall(fun x=>0<=x<256)(n_vext_s8 V V d).
Proof.
 intros V d Hl Hb Hd. unfold n_vext_s8,ngen. rewrite Forall_forall.
 intros x Hx. apply in_map_iff in Hx. destruct Hx as[j[<- Hj]].
 assert(Hjr:0<=j<8) by (vm_compute in Hj; intuition lia). unfold NeonLib.lane.
 destruct(Z.ltb_spec0(j+d)8);apply Znth_range;assumption||lia.
Qed.
Lemma lane_store_one : forall V,n_vst1_lane_s8 V 0=firstn 1(n_vst1_s8 V).
Proof. reflexivity. Qed.
Lemma ext2_store_one : forall V,
 n_vst1_lane_s8(n_vext_s8(n_vext_s8 V V 4)(n_vext_s8 V V 4)2)0=
 win_get 6 1(n_vst1_s8 V).
Proof.
 intro V. unfold n_vst1_lane_s8,n_vext_s8,n_vst1_s8,NeonLib.lane,win_get,sublist,ngen.
 reflexivity.
Qed.
Print Assumptions ext_bytes.
Print Assumptions ext2_store_one.

Lemma vec_store_values : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 n_vst1_s8(qlr_vec(win_get k 8 A)z pm nm o)=qlr_values 8 z pm nm o (win_get k 8 A).
Proof.
 intros. rewrite <- block_vec. apply neon_block_values.
 - rewrite window_length by lia. lia.
 - apply byte_list_window. assumption.
 - assumption.
Qed.
Lemma vec_chunk32 : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 qlr_signedbytes(n_vst1_lane_u32(n_vreinterpret_u32_s8(qlr_vec(win_get k 8 A)z pm nm o))0)=
 qlr_values 4 z pm nm o (win_get k 4 A).
Proof.
 intros. rewrite signed_u32_store by (apply vec_length||apply vec_bytes).
 match goal with |- _ = ?R => change(win_get 0 4(n_vst1_s8(qlr_vec(win_get k 8 A)z pm nm o))=R) end.
 rewrite vec_store_values by assumption. rewrite values_window by lia.
 rewrite Z.add_0_r. reflexivity.
Qed.
Lemma vec_chunk16 : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 qlr_signedbytes(n_vst1_lane_u16(n_vreinterpret_u16_s8(qlr_vec(win_get k 8 A)z pm nm o))0)=
 qlr_values 2 z pm nm o (win_get k 2 A).
Proof.
 intros. rewrite signed_u16_store by (apply vec_length||apply vec_bytes).
 match goal with |- _ = ?R => change(win_get 0 2(n_vst1_s8(qlr_vec(win_get k 8 A)z pm nm o))=R) end.
 rewrite vec_store_values by assumption. rewrite values_window by lia.
 rewrite Z.add_0_r. reflexivity.
Qed.
Lemma vec_chunk16_ext4 : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 let V:=qlr_vec(win_get k 8 A)z pm nm o in
 qlr_signedbytes(n_vst1_lane_u16(n_vreinterpret_u16_s8(n_vext_s8 V V 4))0)=
 qlr_values 2 z pm nm o (win_get(k+4)2 A).
Proof.
 intros. cbv zeta. rewrite signed_u16_store.
 2:apply ext_length.
 2:apply ext_bytes;[apply vec_length|apply vec_bytes|lia].
 match goal with |- _ = ?R => change(firstn(Z.to_nat 2)(n_vst1_s8(n_vext_s8(qlr_vec(win_get k 8 A)z pm nm o)(qlr_vec(win_get k 8 A)z pm nm o)4))=R) end.
 rewrite store_ext_prefix by lia. rewrite vec_store_values by assumption.
 rewrite values_window by lia. reflexivity.
Qed.
Lemma vec_chunk1 : forall k d A z pm nm o,
 0<=k -> k+8<=Zlength A -> 0<=d<=7 -> qlr_byte_list A -> -128<=z<=127 ->
 let V:=qlr_vec(win_get k 8 A)z pm nm o in
 n_vst1_lane_s8(n_vext_s8 V V d)0=
 qlr_values 1 z pm nm o (win_get(k+d)1 A).
Proof.
 intros. cbv zeta. rewrite lane_store_one.
 match goal with |- _ = ?R => change(firstn(Z.to_nat 1)(n_vst1_s8(n_vext_s8(qlr_vec(win_get k 8 A)z pm nm o)(qlr_vec(win_get k 8 A)z pm nm o)d))=R) end.
 rewrite store_ext_prefix by lia. rewrite vec_store_values by assumption.
 rewrite values_window by lia. reflexivity.
Qed.
Lemma vec_chunk1_zero : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 n_vst1_lane_s8(qlr_vec(win_get k 8 A)z pm nm o)0=
 qlr_values 1 z pm nm o (win_get k 1 A).
Proof.
 intros. rewrite lane_store_one.
 match goal with |- _ = ?R => change(win_get 0 1(n_vst1_s8(qlr_vec(win_get k 8 A)z pm nm o))=R) end.
 rewrite vec_store_values by assumption. rewrite values_window by lia.
 rewrite Z.add_0_r. reflexivity.
Qed.
Lemma vec_chunk1_six : forall k A z pm nm o,
 0<=k -> k+8<=Zlength A -> qlr_byte_list A -> -128<=z<=127 ->
 let V:=qlr_vec(win_get k 8 A)z pm nm o in
 n_vst1_lane_s8(n_vext_s8(n_vext_s8 V V 4)(n_vext_s8 V V 4)2)0=
 qlr_values 1 z pm nm o (win_get(k+6)1 A).
Proof.
 intros k A z pm nm o Hk Hl Hb Hz. cbv zeta. rewrite ext2_store_one.
 rewrite vec_store_values by assumption.
 rewrite values_window by lia. reflexivity.
Qed.
Print Assumptions vec_chunk1_six.
