From Coq Require Import ZArith Lia List.
From compcert.lib Require Import Coqlib.
From NeonLib Require Import NeonLib.
From Qlr Require Import Model MemoryFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma s16_wrap_old : forall x,
  NeonLib.s16 (NeonLib.w16 x) = qcv_s16 x.
Proof.
  intros x. unfold NeonLib.s16, NeonLib.w16, qcv_s16, signed_last_nbits.
  change ((if x mod 65536 <? 32768 then x mod 65536 else x mod 65536-65536) =
          (if zlt (x mod 65536) 32768 then x mod 65536 else x mod 65536-65536)).
  destruct (Z.ltb_spec0 (x mod 65536) 32768); destruct (zlt (x mod 65536) 32768); try lia; reflexivity.
Qed.

Lemma s8_wrap_old : forall x,
  NeonLib.s8 (NeonLib.w8 x) = signed_last_nbits x 8.
Proof.
  intros x. unfold NeonLib.s8, NeonLib.w8, signed_last_nbits.
  change ((if x mod 256 <? 128 then x mod 256 else x mod 256-256) =
          (if zlt (x mod 256) 128 then x mod 256 else x mod 256-256)).
  destruct (Z.ltb_spec0 (x mod 256) 128); destruct (zlt (x mod 256) 128); try lia; reflexivity.
Qed.

Lemma s8_wrap_id : forall x, -128<=x<=127 -> NeonLib.s8(NeonLib.w8 x)=x.
Proof.
  intros x H. rewrite s8_wrap_old. apply signed_last_nbits_eq; [lia|]. change(-128<=x<128). lia.
Qed.

Lemma wrap16_mul : forall x y,
  NeonLib.w16(NeonLib.w16 x*y)=NeonLib.w16(x*y).
Proof. intros. unfold NeonLib.w16. apply Z.mul_mod_idemp_l. lia. Qed.

Lemma clip16_old : forall x,
  NeonLib.sat (-32768) 32767 x = qcv_sat16 x.
Proof.
  intros x. unfold NeonLib.sat,qcv_sat16.
  destruct(Z.ltb_spec0 x (-32768)).
  - rewrite Z.min_l by lia. rewrite Z.max_l by lia. reflexivity.
  - destruct(Z.ltb_spec0 32767 x).
    + rewrite Z.min_r by lia. rewrite Z.max_r by lia. reflexivity.
    + rewrite Z.min_l by lia. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma clip8_old : forall x,
  NeonLib.sat (-128) 127 x = qcv_sat8 x.
Proof.
  intros x. unfold NeonLib.sat,qcv_sat8.
  destruct(Z.ltb_spec0 x (-128)).
  - rewrite Z.min_l by lia. rewrite Z.max_l by lia. reflexivity.
  - destruct(Z.ltb_spec0 127 x).
    + rewrite Z.min_r by lia. rewrite Z.max_r by lia. reflexivity.
    + rewrite Z.min_l by lia. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma land_ones16 : forall a, 0<=a<65536 -> Z.land 65535 a = a.
Proof.
  intros a Ha. replace 65535 with (Z.ones 16) by reflexivity.
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. exact Ha.
Qed.

Lemma choose_bsl : forall (c:bool) pm nm,
  Z.lor (Z.land (if c then 65535 else 0) (NeonLib.w16(-pm)))
        (Z.land (Z.lxor (if c then 65535 else 0) 65535) (NeonLib.w16(-nm))) =
  NeonLib.w16(-(if c then pm else nm)).
Proof.
  intros c pm nm. destruct c.
  - rewrite Z.lxor_nilpotent, Z.land_0_l, Z.lor_0_r.
    apply land_ones16. unfold NeonLib.w16. apply Z.mod_pos_bound. lia.
  - rewrite Z.lxor_0_l,Z.land_0_l,Z.lor_0_l.
    apply land_ones16. unfold NeonLib.w16. apply Z.mod_pos_bound. lia.
Qed.

Print Assumptions s16_wrap_old.
Print Assumptions choose_bsl.

Definition qlr_neon_block (W:list Z) z pm nm o : list Z :=
  let D := n_vsubw_s8 (n_vdupq_n_s16 z) (n_vld1_s8 W) in
  let M := n_vcltq_s16 D (n_vmovq_n_s16 0) in
  let S := n_vshlq_n_s16 D 7 in
  let B := n_vbslq_s16 M (n_vdupq_n_s16(-pm)) (n_vdupq_n_s16(-nm)) in
  n_vst1_s8(n_vqmovn_s16(n_vqaddq_s16(n_vqrdmulhq_s16 S B)(n_vdupq_n_s16 o))).

Definition qlr_neon_formula x z pm nm o : Z :=
  let d := NeonLib.w16(NeonLib.s16(NeonLib.w16 z)-NeonLib.s8(NeonLib.w8 x)) in
  let c := NeonLib.s16 d <? 0 in
  let b := Z.lor (Z.land (if c then 65535 else 0) (NeonLib.w16(-pm)))
                (Z.land (Z.lxor (if c then 65535 else 0) 65535) (NeonLib.w16(-nm))) in
  let a := NeonLib.w16(NeonLib.sat (-32768) 32767
        ((NeonLib.s16(NeonLib.w16(d*128))*NeonLib.s16 b+16384)/32768)) in
  NeonLib.s8(NeonLib.nl_qmovn_s16(NeonLib.nl_qadd_s16 a (NeonLib.w16 o))).

Lemma neon_block_lane : forall W z pm nm o j, 0<=j<8 ->
  NeonLib.lane j (qlr_neon_block W z pm nm o) =
  qlr_neon_formula (Znth j W 0) z pm nm o.
Proof.
  intros W z pm nm o j Hj.
  unfold qlr_neon_block, qlr_neon_formula,
    n_vst1_s8,n_vqmovn_s16,n_vqaddq_s16,n_vqrdmulhq_s16,
    n_vshlq_n_s16,n_vsubw_s8,n_vcltq_s16,n_vbslq_s16,n_vmovq_n_s16,
    n_vdupq_n_s16,n_vld1_s8,map1,map2,map3,rep,NeonLib.lane.
  repeat rewrite Znth_ngen by lia. reflexivity.
Qed.

Lemma signed16_sat : forall x, qcv_s16(qcv_sat16 x)=qcv_sat16 x.
Proof. intro x. apply qcv_s16_id. apply qcv_sat16_range. Qed.

Lemma signed8_sat : forall x, signed_last_nbits(qcv_sat8 x)8=qcv_sat8 x.
Proof.
  intro x. apply signed_last_nbits_eq;[lia|].
  pose proof(qcv_sat8_range x). change(-128<=qcv_sat8 x<128). lia.
Qed.

Lemma qrd_formula : forall a b,
  qcv_neon_qrdmulh a b=qcv_sat16((a*b+16384)/32768).
Proof.
  intros a b. unfold qcv_neon_qrdmulh.
  replace(2*a*b+32768)with(2*(a*b)+32768)by ring.
  rewrite qcv_neon_round. reflexivity.
Qed.

Lemma neon_formula_old : forall x z pm nm o,
  -128<=x<=127 -> -128<=z<=127 ->
  qlr_neon_formula x z pm nm o = qlr_neon_lane x z pm nm o.
Proof.
  intros x z pm nm o Hx Hz.
  unfold qlr_neon_formula. cbv zeta.
  repeat rewrite wrap16_mul.
  repeat rewrite s16_wrap_old.
  rewrite s8_wrap_id by exact Hx.
  rewrite (qcv_s16_id z) by lia.
  rewrite (qcv_s16_id(z-x)) by lia.
  rewrite choose_bsl.
  unfold NeonLib.nl_qmovn_s16, NeonLib.nl_qadd_s16.
  repeat rewrite s16_wrap_old.
  repeat rewrite clip16_old. repeat rewrite signed16_sat.
  rewrite s8_wrap_old, clip8_old, signed8_sat.
  unfold qlr_neon_lane, qlr_selected_raw, qcv_neon_lane,
    qcv_subw,qcv_shl7,qcv_neon_add.
  rewrite qcv_seed_equiv, qrd_formula.
  rewrite (qcv_s16_id z) by lia.
  rewrite (qcv_s16_id(z-x)) by lia.
  reflexivity.
Qed.

Print Assumptions neon_formula_old.

Lemma byte_list_nth : forall L j,
  qlr_byte_list L -> 0<=j<Zlength L -> -128<=Znth j L 0<=127.
Proof.
  intros L j H Hj. unfold qlr_byte_list in H. rewrite Forall_forall in H.
  apply H. unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.

Lemma Znth_map0 : forall (f:Z->Z) L j,
  0<=j<Zlength L -> Znth j (map f L) 0=f(Znth j L 0).
Proof.
  intros f L j Hj. unfold Znth.
  rewrite (nth_indep _ 0 (f 0)) by (rewrite length_map; rewrite Zlength_correct in Hj; lia).
  rewrite map_nth. reflexivity.
Qed.

Lemma values_length : forall n z pm nm o L,
  0<=n<=Zlength L -> Zlength(qlr_values n z pm nm o L)=n.
Proof.
  intros n z pm nm o L H. unfold qlr_values.
  rewrite Zlength_correct, length_map, length_firstn.
  rewrite Zlength_correct in H. rewrite Nat.min_l by lia. lia.
Qed.

Lemma values_nth : forall n z pm nm o L j,
  0<=j<n -> n<=Zlength L ->
  Znth j (qlr_values n z pm nm o L) 0=qlr_neon_lane(Znth j L 0)z pm nm o.
Proof.
  intros n z pm nm o L j Hj Hn. unfold qlr_values.
  rewrite Znth_map0.
  - f_equal. unfold Znth. apply nth_firstn. lia.
  - rewrite Zlength_correct, length_firstn. rewrite Zlength_correct in Hn. lia.
Qed.

Lemma neon_block_length : forall W z pm nm o,
  Zlength(qlr_neon_block W z pm nm o)=8.
Proof.
  intros. unfold qlr_neon_block,n_vst1_s8. apply Zlength_ngen. lia.
Qed.

Theorem neon_block_values : forall W z pm nm o,
  8<=Zlength W -> qlr_byte_list W -> -128<=z<=127 ->
  qlr_neon_block W z pm nm o=qlr_values 8 z pm nm o W.
Proof.
  intros W z pm nm o Hl Hb Hz. apply (proj2(list_eq_ext _ _ 0)). split.
  - rewrite neon_block_length,values_length by lia. reflexivity.
  - intros j Hj. rewrite neon_block_length in Hj.
    change(NeonLib.lane j(qlr_neon_block W z pm nm o)=Znth j(qlr_values 8 z pm nm o W)0).
    rewrite neon_block_lane by exact Hj.
    rewrite values_nth by lia.
    apply neon_formula_old; [apply byte_list_nth; [exact Hb|lia]|exact Hz].
Qed.

Print Assumptions neon_block_values.
