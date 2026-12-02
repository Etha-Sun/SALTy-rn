From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Export CorrectionFacts CorrectionLists CorrectionMemory.
From MaxPool Require Import KernelState KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma c05_total_groups_formula : forall K,
  c05_group_total_z K=1+mp_extra_groups K.
Proof.
  intros;unfold c05_group_total_z,c05_group_count.
  rewrite Nat2Z.inj_succ,Z2Nat.id by apply mp_extra_groups_nonnegative;lia.
Qed.

Lemma c05_total_groups_positive : forall K, 1<=c05_group_total_z K.
Proof. intros;rewrite c05_total_groups_formula;pose proof(mp_extra_groups_nonnegative K);lia. Qed.

Lemma c05_group_below_total : forall K group,
  0<=K -> 0<=group -> Z.modulo group 9=0 -> group<mp_pointer_count K ->
  group/9+1<=c05_group_total_z K.
Proof.
  intros K group HK Hg Hmod Hlive;rewrite c05_total_groups_formula.
  pose proof(c05_group_division group Hmod) as Hdiv;unfold c05_group_number in Hdiv.
  assert (Hq:0<=group/9) by (apply Z.div_pos;lia).
  unfold mp_pointer_count in Hlive;unfold mp_extra_groups,mp_remaining.
  destruct (Z.ltb_spec 9 K).
  - replace (K-9+8) with (K-1) by lia.
    pose proof(Z.div_mod(K-1)9 ltac:(lia)).
    pose proof(Z.mod_pos_bound(K-1)9 ltac:(lia));lia.
  - change (group/9+1<=1);lia.
Qed.

Lemma c05_last_group_count : forall K group,
  0<=K -> 0<=group -> Z.modulo group 9=0 -> group<mp_pointer_count K -> K-group<=9 ->
  group/9=mp_extra_groups K.
Proof.
  intros K group HK Hg Hmod Hlive Hlast.
  pose proof(c05_group_division group Hmod) as Hdiv;unfold c05_group_number in Hdiv.
  assert (Hq:0<=group/9) by (apply Z.div_pos;lia).
  unfold mp_pointer_count in Hlive;unfold mp_extra_groups,mp_remaining.
  destruct (Z.ltb_spec 9 K).
  - replace (K-9+8) with (K-1) by lia.
    pose proof(Z.div_mod(K-1)9 ltac:(lia)).
    pose proof(Z.mod_pos_bound(K-1)9 ltac:(lia));lia.
  - change (group/9=0);lia.
Qed.

Lemma c05_completed_final : forall K group,
  0<=K -> 0<=group -> Z.modulo group 9=0 -> group<mp_pointer_count K -> K-group<=9 ->
  c05_completed_z 0 group 0=c05_group_total_z K.
Proof.
  intros;unfold c05_completed_z;change (group/9+1=c05_group_total_z K).
  rewrite c05_total_groups_formula,c05_last_group_count with (K:=K) by assumption;lia.
Qed.

Lemma c05_completed_advance : forall group remaining,
  0<=group -> 9<remaining ->
  c05_completed_z 0 (group+9) (remaining-9)=c05_group_number group+1.
Proof.
  intros group remaining Hg Hr;unfold c05_completed_z,c05_group_number.
  change ((if remaining-9=?0 then (group+9)/9+1 else (group+9)/9)=(group/9+1)).
  assert (E:(remaining-9=?0)=false) by (apply Z.eqb_neq;lia);rewrite E.
  replace (group+9) with (group+1*9) by lia;rewrite Z.div_add by lia;lia.
Qed.

Lemma c05_previous_layout_complete : forall F PT table offset K group vl lo hi previous first,
  0<=vl ->
  c05_previous_layout F PT table offset K group vl lo hi previous first vl --||--
    UIntArray.full previous vl (c05_group_after_words F PT table offset K group vl lo hi)**
    UIntArray.undef_full (previous+4*vl) (128-vl).
Proof.
  intros F PT table offset K group vl lo hi previous first Hvl.
  unfold c05_previous_layout,c05_group_after_words.
  pose proof(c05_previous_length F PT table offset K vl lo hi (S(Z.to_nat group)) Hvl) as Ha.
  pose proof(c05_previous_length F PT table offset K vl lo hi (Z.to_nat group) Hvl) as Hb.
  destruct (first=?1).
  - rewrite sublist_self by lia;split;entailer!.
  - pose proof (c05_update_end
      (c05_previous_words F PT table offset K vl lo hi (Z.to_nat group))
      (c05_previous_words F PT table offset K vl lo hi (S(Z.to_nat group))) ltac:(lia)) as E.
    rewrite Hb in E;rewrite E;split;entailer!.
Qed.

Lemma c05_after_words_z : forall F PT table offset K group vl lo hi,
  0<=group ->
  c05_group_after_words F PT table offset K group vl lo hi=
    c05_previous_words_z F PT table offset K vl lo hi (group+1).
Proof.
  intros;unfold c05_group_after_words,c05_previous_words_z.
  replace (group+1) with (Z.succ group) by lia;rewrite Z2Nat.inj_succ by assumption;reflexivity.
Qed.

Lemma c05_lanes_range_forget : forall n F PT table offset K group vl base loaded start,
  0<=vl<=128 ->
  c05_lanes_range F PT table offset K group vl base loaded start n |--
    UIntArray.undef_full (base+512*start) (128*Z.of_nat n).
Proof.
  induction n as [|n IH];intros F PT table offset K group vl base loaded start Hvl.
  - cbn [c05_lanes_range];rewrite Z.mul_0_r,UIntArray.undef_full_empty;entailer!.
  - cbn [c05_lanes_range];destruct (start<?loaded).
    + unfold c05_lane_slot.
      rewrite (c05_forget_prefix (base+512*start) vl 128
        (c05_row_words F PT table offset K group start vl) Hvl).
      rewrite (IH F PT table offset K group vl base loaded (start+1) Hvl).
      rewrite Nat2Z.inj_succ.
      rewrite (c05_undef_prefix_split (base+512*start) 128 (128*Z.succ(Z.of_nat n))) by lia.
      replace (128*Z.succ(Z.of_nat n)-128) with (128*Z.of_nat n) by lia.
      replace (base+512*start+4*128) with (base+512*(start+1)) by lia;entailer!.
    + rewrite (IH F PT table offset K group vl base loaded (start+1) Hvl).
      rewrite Nat2Z.inj_succ.
      rewrite (c05_undef_prefix_split (base+512*start) 128 (128*Z.succ(Z.of_nat n))) by lia.
      replace (128*Z.succ(Z.of_nat n)-128) with (128*Z.of_nat n) by lia.
      replace (base+512*start+4*128) with (base+512*(start+1)) by lia;entailer!.
Qed.

Lemma c05_lanes_forget : forall F PT table offset K group vl base loaded,
  0<=vl<=128 ->
  c05_lanes F PT table offset K group vl base loaded |--UIntArray.undef_full base 1152.
Proof.
  intros;unfold c05_lanes.
  eapply derivable1_trans;[apply c05_lanes_range_forget;assumption|].
  change (UIntArray.undef_full (base+0) 1152 |--UIntArray.undef_full base 1152).
  rewrite Z.add_0_r;entailer!.
Qed.
