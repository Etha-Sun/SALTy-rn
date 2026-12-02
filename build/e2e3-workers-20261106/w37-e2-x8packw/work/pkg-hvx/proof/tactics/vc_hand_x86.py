"""Hand-written proofs of the VCs of the x86 unit, keyed by the VC name without the kernel prefix ('safe_' prefix for safe_load_u64).
Placeholder: @NAME@ = the full VC name."""

HAND = {}

# ---- outer structure: same shape as the RVV unit (pack_refh buffer with the first D bytes finished)
HAND['entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  prop_apply (uc_full_facts wb (g_pre * nc_pre * kc_pre) X). Intros.
  match goal with H : Forall _ X /\\ _ |- _ => destruct H as [HXf _] end.
  bndf.
  quot2div. unfold ofs3 in *.
  pose proof (Zlength_nonneg O0) as HZ0.
  rewrite Z.sub_diag. rewrite !Z.mul_0_l.
  unfold zmin. rewrite Z.min_l by lia.
  unfold pbuf. rewrite (Zsublist_nil (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 0) by lia.
  rewrite (sublist_self O0 (Zlength O0)) by lia. simpl app.
  unfold out_buf. rewrite HX, HBl.
  split_pure.
  all: try (unfold wts_ok; assumption).
  all: try (first [ assumption | ring | lia ]).
  all: try fin_sp.
"""

HAND['entail_wit_3'] = """
  unfold @NAME@. right. intros.
  fixsz. bndf.
  quot2div. unfold ofs2, ofs3 in *.
  subst b out weights.
  rewrite Z.sub_diag. rewrite Z.div_0_l by lia. rewrite ?Z.add_0_r.
  split_pure.
  all: try (first [ assumption | ring | reflexivity | lia ]).
  all: try exact (derivable1_refl _).
"""

HAND['entail_wit_5'] = """
  unfold @NAME@. right. intros.
  clear PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39.
  kpre.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  subst out.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv).
  { unfold zmin. apply Z.min_l. lia. }
  rewrite HDz.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; assumption. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  sep_apply (block_split ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 ((gg * NBv + nb) * BLKv) (pay kc_pre) NTv
     HD0 Hpg Hbt ltac:(lia) HO0).
  assert (HM1 : 0 <= gg * nc_pre * kc_pre) by (apply Z.mul_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg | ]; lia).
  assert (HM2 : 0 <= (nc_pre - n) * kc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HL1 : (gg * nc_pre + (nc_pre - n) + 8) * kc_pre <= g_pre * nc_pre * kc_pre).
  { apply Z.mul_le_mono_nonneg_r; [ lia | ].
    assert (Eg : (gg + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia).
    rewrite Z.mul_add_distr_r in Eg. lia. }
  assert (HL2 : (gg * nc_pre + (nc_pre - n) + 8) * kc_pre = gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 8 * kc_pre) by ring.
  rewrite HL2 in HL1.
  assert (HPAY' : 64 * ((kc_pre + 7) / 8) = pay kc_pre - 32) by (unfold pay, kbc; lia).
  rewrite HPAY.
  rewrite HPAY'.
  rewrite ?Z.add_0_r.
  fin_sp.
"""

HAND['entail_wit_6'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 1) by (destruct PreH11 as [[? ?] | [? ?]]; [ congruence | assumption ]).
  pose proof (bwin_from bb Bl hb b g_pre g nc_pre n 8 Hhb PreH5 PreH6 PreH2 PreH3 ltac:(lia) ltac:(lia) HBl PreH10) as Hwin.
  unfold bwin_ok in Hwin. destruct Hwin as (Hw1 & Hw2 & Hw3).
  sep_apply slot_to_undef.
  quot2div. rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  split_pure.
  all: first [ assumption | lia | fin_sp ].
"""

HAND['entail_wit_7'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 0) by (destruct PreH11 as [[? ?] | [? ?]]; [ assumption | congruence ]).
  sep_apply slot_to_undef.
  quot2div. rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  split_pure.
  all: first [ assumption | lia | fin_sp ].
"""

HAND['entail_wit_8_1'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  assert (Hhb : hb = 1) by assumption. subst hb.
  subst out.
  assert (Hnbr : 0 <= nb < nblk nc_pre).
  { unfold nblk. split.
    - subst nb. apply Z.div_pos; lia.
    - assert (nb + 1 <= (nc_pre + 7) / 8) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hggr : 0 <= gg < g_pre) by (subst gg; lia).
  pose proof (blk_total g_pre nc_pre kc_pre extra_bytes_pre Hnc1 Hkc1 ltac:(lia) gg nb Hggr Hnbr) as Hbt.
  rewrite <- HNB, <- HBLK, <- HNT2 in Hbt.
  pose proof (PAY_ge 0 kc_pre 0 Hkc1) as Hpg.
  assert (HNBp : 1 <= NBv) by (rewrite PreH12; apply Z.div_le_lower_bound; lia).
  assert (HD0 : 0 <= (gg * NBv + nb) * BLKv).
  { apply Z.mul_nonneg_nonneg; [ | lia ].
    apply Z.add_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | subst nb; apply Z.div_pos; lia ]. }
  assert (Hwo : (b - bb) / 4 = gg * nc_pre + (nc_pre - n)).
  { rewrite PreH9. replace (bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * (gg * nc_pre + (nc_pre - n))) by ring.
    rewrite Z.mul_comm. apply Z.div_mul. lia. }
  assert (Hbb0 : 0 <= b - bb).
  { rewrite PreH9. assert (0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  try rewrite (Z.quot_div_nonneg (b - bb) 4 Hbb0 ltac:(lia)).
  rewrite Hwo.
  assert (Hwin : 0 <= gg * nc_pre).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hwl : gg * nc_pre + (nc_pre - n) + 8 <= Zlength Bl).
  { rewrite HBl. assert (Eg : (gg + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia). rewrite Z.mul_add_distr_r in Eg. lia. }
  rewrite (x86_bias_store Bl (gg * nc_pre + (nc_pre - n))) by lia.
  assert (HHv : hdr_val 1 Bl (gg * nc_pre + (nc_pre - n)) 8 (sublist ((gg * NBv + nb) * BLKv) ((gg * NBv + nb) * BLKv + 32) O0)
     = bytes_of_words (sublist (gg * nc_pre + (nc_pre - n)) (gg * nc_pre + (nc_pre - n) + 8) Bl)).
  { rewrite hdr_val_split.
    - rewrite (Zsublist_nil (sublist ((gg * NBv + nb) * BLKv) ((gg * NBv + nb) * BLKv + 32) O0) (4 * 8) 32) by lia. rewrite app_nil_r. reflexivity.
    - lia.
    - lia.
    - lia.
    - lia.
    - rewrite Zlength_sublist by lia. lia. }
  rewrite HHv.
  assert (Eb : b + 8 * 4 = bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 8))) by (rewrite PreH9; ring).
  assert (HBp : BLKv = pay kc_pre + extra_bytes_pre) by (rewrite HBLK; reflexivity).
  unfold hdr_out, hdr_done.
  unfold gg in *.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite Z.sub_diag. rewrite UCharArray.undef_full_empty.
  split_pure.
  all: first [ assumption | (rewrite <- PreH12, <- PreH13; lia) | (right; split; [ reflexivity | lia ]) | idtac ].
  all: rewrite ?Z.add_0_r, ?Z.mul_1_r in *.
  all: try (replace (8 * 4) with 32 by lia).
  all: try entailer!.
"""

HAND['entail_wit_8_2'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 0) by assumption. subst hb.
  subst out.
  rewrite x86_zero_store.
  rewrite hdr_val_zero by reflexivity.
  assert (Eb : b = bb + 4 * (0 * (gg * nc_pre + (nc_pre - n) + 8))) by (rewrite PreH9; ring).
  unfold hdr_out, hdr_done.
  unfold gg in *.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite Z.sub_diag. rewrite UCharArray.undef_full_empty.
  split_pure.
  all: first [ assumption | (rewrite <- PreH12, <- PreH13; lia) | (right; split; [ reflexivity | lia ]) | idtac ].
  all: rewrite ?Z.add_0_r, ?Z.mul_1_r in *.
  all: try (replace (8 * 4) with 32 by lia).
  all: try entailer!.
"""

HAND['entail_wit_9'] = """
  unfold @NAME@. right. intros.
  kpre.
  rewrite Z.sub_diag. rewrite ?Z.mul_0_r, ?Z.add_0_r.
  unfold out_pfx.
  rewrite (Zsublist_nil (pack_k8 kc_pre X (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre) (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 1 * kc_pre)
     (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 2 * kc_pre) (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 3 * kc_pre)
     (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 4 * kc_pre) (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 5 * kc_pre)
     (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 6 * kc_pre) (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 7 * kc_pre)) 0 0) by lia.
  rewrite UCharArray.full_empty.
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  subst out.
  split_pure.
  all: first [ assumption | lia | reflexivity | idtac ].
  all: try entailer!.
"""

HAND['entail_wit_11'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split8m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 256) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""


HAND['entail_wit_12'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  Exists (k_2 - 32) g_2 n_2.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  assert (Hkb : 8 * (kc_pre - k_2) + 256 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm32 : (kc_pre - (k_2 - 32)) mod 32 = 0).
  { replace (kc_pre - (k_2 - 32)) with ((kc_pre - k_2) + 1 * 32) by lia. rewrite Z.mod_add by lia. assumption. }
  assert (Hm8 : (kc_pre - k_2) mod 8 = 0) by (apply mod32_mod8; assumption).
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0_2 - wb = O0 + (kc_pre - k_2)) by lia;
    assert (E1 : w1_2 - wb = O1 + (kc_pre - k_2)) by lia;
    assert (E2 : w2_2 - wb = O2 + (kc_pre - k_2)) by lia;
    assert (E3 : w3_2 - wb = O3 + (kc_pre - k_2)) by lia;
    assert (E4 : w4_2 - wb = O4 + (kc_pre - k_2)) by lia;
    assert (E5 : w5_2 - wb = O5 + (kc_pre - k_2)) by lia;
    assert (E6 : w6_2 - wb = O6 + (kc_pre - k_2)) by lia;
    assert (E7 : w7_2 - wb = O7 + (kc_pre - k_2)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out_2 + 224 * 1) 32 (x86_store_bytes_u ?V7 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 192 * 1) 32 (x86_store_bytes_u ?V6 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 160 * 1) 32 (x86_store_bytes_u ?V5 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 128 * 1) 32 (x86_store_bytes_u ?V4 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 96 * 1) 32 (x86_store_bytes_u ?V3 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 64 * 1) 32 (x86_store_bytes_u ?V2 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out_2 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (k32_slice_eq X kc_pre (kc_pre - k_2) O0 O1 O2 O3 O4 O5 O6 O7 V0 V1 V2 V3 V4 V5 V6 V7 HXr ltac:(lia) Hm8 ltac:(lia) ltac:(reflexivity)) as Hsl;
      sep_apply (k32_merge0 (ob + ofs2 (ofs2 (g_pre - g_2) NBv + (nc_pre - n_2) / 8) BLKv + 32) out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 V2 V3 V4 V5 V6 V7 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k_2)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (Ed : 8 * (kc_pre - (k_2 - 32)) = 8 * (kc_pre - k_2) + 256) by lia;
      rewrite Ed;
      rewrite (sublist_split 0 (8 * (kc_pre - k_2) + 256) (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by (try lia; try (rewrite Zlength_pack_k8; lia));
      rewrite <- Hsl
    end end end end end end end end
  end.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 256)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 256) by lia.
  subst out_2.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | (rewrite <- PreH7; exact PreH8) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm32 | assumption ]) | idtac ].
  all: try entailer!.
  all: first [ assumption | lia | (rewrite <- PreH7; exact PreH8) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm32 | assumption ]) | idtac ].
"""


HAND['entail_wit_15'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split2m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""


HAND['entail_wit_16'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  Exists (k_2 - 8) g_2 n_2.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  assert (Hkb : 8 * (kc_pre - k_2) + 64 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm8 : (kc_pre - k_2) mod 8 = 0) by assumption.
  assert (Hm8' : (kc_pre - (k_2 - 8)) mod 8 = 0).
  { replace (kc_pre - (k_2 - 8)) with ((kc_pre - k_2) + 1 * 8) by lia. rewrite Z.mod_add by lia. assumption. }
  repeat match goal with
  | H : ?r = conv_u64_s64 ?q |- context [?r] => rewrite H
  | H : ?q = le_word ?T ?i 8 |- context [?q] => rewrite H
  end.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0_2 - wb = O0 + (kc_pre - k_2)) by lia;
    assert (E1 : w1_2 - wb = O1 + (kc_pre - k_2)) by lia;
    assert (E2 : w2_2 - wb = O2 + (kc_pre - k_2)) by lia;
    assert (E3 : w3_2 - wb = O3 + (kc_pre - k_2)) by lia;
    assert (E4 : w4_2 - wb = O4 + (kc_pre - k_2)) by lia;
    assert (E5 : w5_2 - wb = O5 + (kc_pre - k_2)) by lia;
    assert (E6 : w6_2 - wb = O6 + (kc_pre - k_2)) by lia;
    assert (E7 : w7_2 - wb = O7 + (kc_pre - k_2)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out_2 + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out_2 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (k8_slice_eq X kc_pre (kc_pre - k_2) O0 O1 O2 O3 O4 O5 O6 O7 HXr ltac:(lia) Hm8 ltac:(lia)) as Hsl;
      sep_apply (k8_merge0 (ob + ofs2 (ofs2 (g_pre - g_2) NBv + (nc_pre - n_2) / 8) BLKv + 32) out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k_2)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (Ed : 8 * (kc_pre - (k_2 - 8)) = 8 * (kc_pre - k_2) + 64) by lia;
      rewrite Ed;
      rewrite (sublist_split 0 (8 * (kc_pre - k_2) + 64) (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by (try lia; try (rewrite Zlength_pack_k8; lia));
      rewrite <- Hsl
    end end
  end.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 64)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 64) by lia.
  subst out_2.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | (rewrite <- PreH23; exact PreH24) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm8' | assumption ]) | idtac ].
  all: try entailer!.
  all: first [ assumption | lia | (rewrite <- PreH23; exact PreH24) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm8' | assumption ]) | idtac ].
"""


HAND['entail_wit_13'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  assert (HH : (kc_pre - k) mod 8 = 0) by (apply mod32_mod8; assumption).
  entailer!.
  all: try (rewrite Z.rem_mod_nonneg by lia; assumption).
"""


HAND['entail_wit_17'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split2m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""


HAND['entail_wit_18_1'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst NBv BLKv.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  assert (Hkb : 64 * ((kc_pre + 7) / 8) = 8 * (kc_pre - k) + 64) by lia.
  assert (Hkb2 : 8 * (kc_pre - k) + 64 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm8 : (kc_pre - k) mod 8 = 0) by assumption.
  repeat match goal with
  | H : ?r = conv_u64_s64 ?q |- context [?r] => rewrite H
  | H : ?q = le_word ?T ?i ?n |- context [?q] => rewrite H
  end.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0 - wb = O0 + (kc_pre - k)) by lia;
    assert (E1 : w1 - wb = O1 + (kc_pre - k)) by lia;
    assert (E2 : w2 - wb = O2 + (kc_pre - k)) by lia;
    assert (E3 : w3 - wb = O3 + (kc_pre - k)) by lia;
    assert (E4 : w4 - wb = O4 + (kc_pre - k)) by lia;
    assert (E5 : w5 - wb = O5 + (kc_pre - k)) by lia;
    assert (E6 : w6 - wb = O6 + (kc_pre - k)) by lia;
    assert (E7 : w7 - wb = O7 + (kc_pre - k)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (krem_slice_eq X kc_pre (kc_pre - k) k O0 O1 O2 O3 O4 O5 O6 O7 HXr ltac:(lia) ltac:(lia) Hm8 ltac:(lia)) as Hsl;
      unfold k8_vec in Hsl;
      sep_apply (k8_merge0 (ob + ofs2 (ofs2 (g_pre - g) ((nc_pre + 7) / 8) + (nc_pre - n) / 8) (32 + 64 * ((kc_pre + 7) / 8) + extra_bytes_pre) + 32) out (8 * (kc_pre - k)) (sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (HPK : Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = 8 * (kc_pre - k) + 64) by (rewrite Zlength_pack_k8 by lia; unfold kbc; lia);
      assert (Hcat : sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 = pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7);
      [ rewrite Hsl; rewrite <- (sublist_split 0 (8 * (kc_pre - k) + 64) (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia;
        replace (8 * (kc_pre - k) + 64) with (Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia; apply sublist_self; reflexivity
      | rewrite Hcat ]
    end end
  end.
  rewrite Hkb in *.
  replace (8 * (kc_pre - k) + 64 - 8 * (kc_pre - k) - 64) with 0 by lia.
  rewrite UCharArray.undef_full_empty.
  unfold kout, out_pfx.
  subst out.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | idtac ].
  all: try entailer!.
"""


HAND['entail_wit_18_2'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst NBv BLKv.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  assert (Hk0 : k = 0) by lia.
  assert (Hkb : 64 * ((kc_pre + 7) / 8) = 8 * (kc_pre - k)) by lia.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (HPK : Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = 8 * (kc_pre - k)) by (rewrite Zlength_pack_k8 by lia; unfold kbc; lia);
    assert (Hfull : sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)
      by (replace (8 * (kc_pre - k)) with (Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia; apply sublist_self; reflexivity);
    rewrite Hfull
  end.
  rewrite Hkb in *.
  replace (8 * (kc_pre - k) - 8 * (kc_pre - k)) with 0 by lia.
  rewrite UCharArray.undef_full_empty.
  unfold kout, out_pfx.
  subst out.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | idtac ].
  all: try entailer!.
"""


HAND['entail_wit_19'] = """
  unfold @NAME@. right. intros.
  rename n_2 into n. rename g_2 into g. rename out_2 into out. rename b_2 into b. rename weights_2 into weights. rename w0_2 into w0.
  fixsz.
  kpre.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  pose proof (ref_blk_hdr g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 Hex0 gg nb Hggr Hnbr ltac:(rewrite HO0; exact HNT2)) as Hhdr.
  pose proof (ref_blk_tile g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 Hex0 gg nb Hggr Hnbr) as Htile.
  rewrite <- HNB, <- HBLK in Hhdr, Htile.
  assert (Hrows : rows_of nc_pre nb = 8) by (unfold rows_of; rewrite Z.min_l; lia).
  rewrite Hrows in Hhdr, Htile.
  replace (gg * nc_pre + nb * 8) with (gg * nc_pre + (nc_pre - n)) in Hhdr, Htile by lia.
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 0 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre) in Htile by (replace (Z.min 0 (8 - 1)) with 0 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 1 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 1 * kc_pre) in Htile by (replace (Z.min 1 (8 - 1)) with 1 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 2 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 2 * kc_pre) in Htile by (replace (Z.min 2 (8 - 1)) with 2 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 3 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 3 * kc_pre) in Htile by (replace (Z.min 3 (8 - 1)) with 3 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 4 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 4 * kc_pre) in Htile by (replace (Z.min 4 (8 - 1)) with 4 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 5 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 5 * kc_pre) in Htile by (replace (Z.min 5 (8 - 1)) with 5 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 6 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 6 * kc_pre) in Htile by (replace (Z.min 6 (8 - 1)) with 6 by reflexivity; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 7 (8 - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + 7 * kc_pre) in Htile by (replace (Z.min 7 (8 - 1)) with 7 by reflexivity; ring).
  rewrite <- Htile.
  rewrite <- Hhdr.
  assert (Hn1 : (nc_pre - (n - 8)) / 8 = nb + 1) by (replace (nc_pre - (n - 8)) with ((nb + 1) * 8) by lia; apply Z.div_mul; lia).
  Exists g (n - 8).
  rewrite Hn1.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv) by (unfold zmin; apply Z.min_l; lia).
  rewrite HDz.
  rewrite HPAY.
  replace (64 * ((kc_pre + 7) / 8)) with (pay kc_pre - 32) by (unfold pay, kbc; lia).
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv) by (rewrite HNT2; apply ref_len; assumption).
  assert (Hgap : forall p, (gg * NBv + nb) * BLKv + pay kc_pre <= p < Z.min ((gg * NBv + nb) * BLKv + BLKv) NTv ->
     Znth p (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 = Znth p O0 0).
  { intros p Hp.
    pose proof (ref_blk_gap g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hnc1 Hkc1 Hex0 gg nb p Hggr Hnbr) as Hgp0.
    rewrite <- HNB, <- HBLK, <- HNT2 in Hgp0.
    apply Hgp0. replace ((gg * NBv + nb + 1) * BLKv) with ((gg * NBv + nb) * BLKv + BLKv) by ring. exact Hp. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  sep_apply (block_merge ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 _ _ ((gg * NBv + nb) * BLKv) (pay kc_pre) BLKv NTv
     HD0 Hpg HBpay Hbt HRL ltac:(lia) eq_refl eq_refl Hgap).
  assert (HFin : (gg * NBv + (nb + 1)) * BLKv = (gg * NBv + nb) * BLKv + BLKv) by ring.
  rewrite HFin.
  assert (Hmod' : (nc_pre - (n - 8)) mod 8 = 0).
  { replace (nc_pre - (n - 8)) with ((nc_pre - n) + 1 * 8) by lia. rewrite Z.mod_add by lia. assumption. }
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (Hout : out = ob + (gg * NBv + nb) * BLKv + pay kc_pre) by (unfold pay, kbc; lia).
  assert (HBp : BLKv = pay kc_pre + extra_bytes_pre) by (rewrite HBLK; reflexivity).
  assert (Hwrap : unsigned_last_nbits (unsigned_last_nbits out 64 + extra_bytes_pre) 64 = ob + ((gg * NBv + nb) * BLKv + BLKv)).
  { rewrite (unsigned_last_nbits_eq out 64) by (rewrite Hout; lia).
    rewrite (unsigned_last_nbits_eq (out + extra_bytes_pre) 64) by (rewrite Hout; lia).
    rewrite Hout, HBp. lia. }
  rewrite <- HBp.
  unfold zmin.
  subst gg.
  assert (Hbf : bias_flag hb (bb + 4 * (hb * ((g_pre - g) * nc_pre + (nc_pre - (n - 8)) + 0)))).
  { assert (Hbe : b = bb + 4 * (hb * ((g_pre - g) * nc_pre + (nc_pre - (n - 8)) + 0))) by eqring. rewrite <- Hbe. assumption. }
  split_pure.
  all: first [ (fin3 ltac:(first [ eqring | (rewrite Z.rem_mod_nonneg by lia; exact Hmod') | exact Hwrap | exact Hbf ])) | idtac ].
  all: try exact (derivable1_refl _).
  all: try lia.
"""

HAND['entail_wit_20_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_20_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_21_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_21_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_22_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_22_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_23_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_23_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_24_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_24_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_25_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_25_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_26'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_39'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split8m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 256) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""

HAND['entail_wit_40'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  Exists (k_2 - 32) g_2 n_2.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  assert (Hkb : 8 * (kc_pre - k_2) + 256 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm32 : (kc_pre - (k_2 - 32)) mod 32 = 0).
  { replace (kc_pre - (k_2 - 32)) with ((kc_pre - k_2) + 1 * 32) by lia. rewrite Z.mod_add by lia. assumption. }
  assert (Hm8 : (kc_pre - k_2) mod 8 = 0) by (apply mod32_mod8; assumption).
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0_2 - wb = O0 + (kc_pre - k_2)) by lia;
    assert (E1 : w1_2 - wb = O1 + (kc_pre - k_2)) by lia;
    assert (E2 : w2_2 - wb = O2 + (kc_pre - k_2)) by lia;
    assert (E3 : w3_2 - wb = O3 + (kc_pre - k_2)) by lia;
    assert (E4 : w4_2 - wb = O4 + (kc_pre - k_2)) by lia;
    assert (E5 : w5_2 - wb = O5 + (kc_pre - k_2)) by lia;
    assert (E6 : w6_2 - wb = O6 + (kc_pre - k_2)) by lia;
    assert (E7 : w7_2 - wb = O7 + (kc_pre - k_2)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out_2 + 224 * 1) 32 (x86_store_bytes_u ?V7 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 192 * 1) 32 (x86_store_bytes_u ?V6 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 160 * 1) 32 (x86_store_bytes_u ?V5 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 128 * 1) 32 (x86_store_bytes_u ?V4 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 96 * 1) 32 (x86_store_bytes_u ?V3 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 64 * 1) 32 (x86_store_bytes_u ?V2 32)] =>
    match goal with |- context [UCharArray.full (out_2 + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out_2 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (k32_slice_eq X kc_pre (kc_pre - k_2) O0 O1 O2 O3 O4 O5 O6 O7 V0 V1 V2 V3 V4 V5 V6 V7 HXr ltac:(lia) Hm8 ltac:(lia) ltac:(reflexivity)) as Hsl;
      sep_apply (k32_merge0 (ob + ofs2 (ofs2 (g_pre - g_2) NBv + (nc_pre - n_2) / 8) BLKv + 32) out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 V2 V3 V4 V5 V6 V7 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k_2)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (Ed : 8 * (kc_pre - (k_2 - 32)) = 8 * (kc_pre - k_2) + 256) by lia;
      rewrite Ed;
      rewrite (sublist_split 0 (8 * (kc_pre - k_2) + 256) (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by (try lia; try (rewrite Zlength_pack_k8; lia));
      rewrite <- Hsl
    end end end end end end end end
  end.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 256)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 256) by lia.
  subst out_2.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | (rewrite <- PreH7; exact PreH8) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm32 | assumption ]) | idtac ].
  all: try entailer!.
  all: first [ assumption | lia | (rewrite <- PreH7; exact PreH8) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm32 | assumption ]) | idtac ].
"""

HAND['entail_wit_41'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  assert (HH : (kc_pre - k) mod 8 = 0) by (apply mod32_mod8; assumption).
  entailer!.
  all: try (rewrite Z.rem_mod_nonneg by lia; assumption).
"""

HAND['entail_wit_43'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split2m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""

HAND['entail_wit_44'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  Exists (k_2 - 8) g_2 n_2.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (kbc8 kc_pre ltac:(lia)) as Hk8.
  assert (Hkb : 8 * (kc_pre - k_2) + 64 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm8 : (kc_pre - k_2) mod 8 = 0) by assumption.
  assert (Hm8' : (kc_pre - (k_2 - 8)) mod 8 = 0).
  { replace (kc_pre - (k_2 - 8)) with ((kc_pre - k_2) + 1 * 8) by lia. rewrite Z.mod_add by lia. assumption. }
  repeat match goal with
  | H : ?r = conv_u64_s64 ?q |- context [?r] => rewrite H
  | H : ?q = le_word ?T ?i 8 |- context [?q] => rewrite H
  end.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0_2 - wb = O0 + (kc_pre - k_2)) by lia;
    assert (E1 : w1_2 - wb = O1 + (kc_pre - k_2)) by lia;
    assert (E2 : w2_2 - wb = O2 + (kc_pre - k_2)) by lia;
    assert (E3 : w3_2 - wb = O3 + (kc_pre - k_2)) by lia;
    assert (E4 : w4_2 - wb = O4 + (kc_pre - k_2)) by lia;
    assert (E5 : w5_2 - wb = O5 + (kc_pre - k_2)) by lia;
    assert (E6 : w6_2 - wb = O6 + (kc_pre - k_2)) by lia;
    assert (E7 : w7_2 - wb = O7 + (kc_pre - k_2)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out_2 + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out_2 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (k8_slice_eq X kc_pre (kc_pre - k_2) O0 O1 O2 O3 O4 O5 O6 O7 HXr ltac:(lia) Hm8 ltac:(lia)) as Hsl;
      sep_apply (k8_merge0 (ob + ofs2 (ofs2 (g_pre - g_2) NBv + (nc_pre - n_2) / 8) BLKv + 32) out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k_2)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (Ed : 8 * (kc_pre - (k_2 - 8)) = 8 * (kc_pre - k_2) + 64) by lia;
      rewrite Ed;
      rewrite (sublist_split 0 (8 * (kc_pre - k_2) + 64) (8 * (kc_pre - k_2)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by (try lia; try (rewrite Zlength_pack_k8; lia));
      rewrite <- Hsl
    end end
  end.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 64)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 64) by lia.
  subst out_2.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | (rewrite <- PreH23; exact PreH24) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm8' | assumption ]) | idtac ].
  all: try entailer!.
  all: first [ assumption | lia | (rewrite <- PreH23; exact PreH24) | (rewrite Z.rem_mod_nonneg by lia; first [ exact Hm8' | assumption ]) | idtac ].
"""

HAND['entail_wit_45'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  subst out.
  match goal with |- context [UCharArray.undef_full ?x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k))] =>
    sep_apply (uc_undef_split2m x (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) ltac:(lia) ltac:(lia)) end.
  entailer!.
"""

HAND['entail_wit_46_1'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst NBv BLKv.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite ?Z.sub_diag. repeat rewrite UCharArray.undef_full_empty.
  match goal with H : wts_ok X |- _ => pose proof (bytes_znth X H) as HXr end.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  assert (Hkb : 64 * ((kc_pre + 7) / 8) = 8 * (kc_pre - k) + 64) by lia.
  assert (Hkb2 : 8 * (kc_pre - k) + 64 <= 64 * kbc kc_pre) by (unfold kbc; lia).
  assert (Hm8 : (kc_pre - k) mod 8 = 0) by assumption.
  repeat match goal with
  | H : ?r = conv_u64_s64 ?q |- context [?r] => rewrite H
  | H : ?q = le_word ?T ?i ?n |- context [?q] => rewrite H
  end.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (E0 : w0 - wb = O0 + (kc_pre - k)) by lia;
    assert (E1 : w1 - wb = O1 + (kc_pre - k)) by lia;
    assert (E2 : w2 - wb = O2 + (kc_pre - k)) by lia;
    assert (E3 : w3 - wb = O3 + (kc_pre - k)) by lia;
    assert (E4 : w4 - wb = O4 + (kc_pre - k)) by lia;
    assert (E5 : w5 - wb = O5 + (kc_pre - k)) by lia;
    assert (E6 : w6 - wb = O6 + (kc_pre - k)) by lia;
    assert (E7 : w7 - wb = O7 + (kc_pre - k)) by lia;
    rewrite E0, E1, E2, E3, E4, E5, E6, E7;
    match goal with |- context [UCharArray.full (out + 32 * 1) 32 (x86_store_bytes_u ?V1 32)] =>
    match goal with |- context [UCharArray.full out 32 (x86_store_bytes_u ?V0 32)] =>
      pose proof (krem_slice_eq X kc_pre (kc_pre - k) k O0 O1 O2 O3 O4 O5 O6 O7 HXr ltac:(lia) ltac:(lia) Hm8 ltac:(lia)) as Hsl;
      unfold k8_vec in Hsl;
      sep_apply (k8_merge0 (ob + ofs2 (ofs2 (g_pre - g) ((nc_pre + 7) / 8) + (nc_pre - n) / 8) (32 + 64 * ((kc_pre + 7) / 8) + extra_bytes_pre) + 32) out (8 * (kc_pre - k)) (sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) V0 V1 ltac:(lia) (Zlength_pfx X kc_pre (8 * (kc_pre - k)) O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia));
      assert (HPK : Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = 8 * (kc_pre - k) + 64) by (rewrite Zlength_pack_k8 by lia; unfold kbc; lia);
      assert (Hcat : sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) ++ x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 = pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7);
      [ rewrite Hsl; rewrite <- (sublist_split 0 (8 * (kc_pre - k) + 64) (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia;
        replace (8 * (kc_pre - k) + 64) with (Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia; apply sublist_self; reflexivity
      | rewrite Hcat ]
    end end
  end.
  rewrite Hkb in *.
  replace (8 * (kc_pre - k) + 64 - 8 * (kc_pre - k) - 64) with 0 by lia.
  rewrite UCharArray.undef_full_empty.
  unfold kout, out_pfx.
  subst out.
  rewrite ?Z.mul_1_r.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | idtac ].
  all: try entailer!.
"""

HAND['entail_wit_46_2'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst NBv BLKv.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (kc_pre - k) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (kc_pre - k) 8 ltac:(lia)) as B2.
  assert (Hk0 : k = 0) by lia.
  assert (Hkb : 64 * ((kc_pre + 7) / 8) = 8 * (kc_pre - k)) by lia.
  match goal with |- context [pack_k8 kc_pre X ?O0 ?O1 ?O2 ?O3 ?O4 ?O5 ?O6 ?O7] =>
    assert (HPK : Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = 8 * (kc_pre - k)) by (rewrite Zlength_pack_k8 by lia; unfold kbc; lia);
    assert (Hfull : sublist 0 (8 * (kc_pre - k)) (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7) = pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)
      by (replace (8 * (kc_pre - k)) with (Zlength (pack_k8 kc_pre X O0 O1 O2 O3 O4 O5 O6 O7)) by lia; apply sublist_self; reflexivity);
    rewrite Hfull
  end.
  rewrite Hkb in *.
  replace (8 * (kc_pre - k) - 8 * (kc_pre - k)) with 0 by lia.
  rewrite UCharArray.undef_full_empty.
  unfold kout, out_pfx.
  subst out.
  rewrite ?Z.add_assoc.
  split_pure.
  all: first [ assumption | lia | idtac ].
  all: try entailer!.
"""

HAND['entail_wit_27'] = """
  unfold @NAME@. right. intros.
  kpre.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  subst out.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv).
  { unfold zmin. apply Z.min_l. lia. }
  rewrite HDz.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; assumption. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  sep_apply (block_split ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 ((gg * NBv + nb) * BLKv) (pay kc_pre) NTv
     HD0 Hpg Hbt ltac:(lia) HO0).
  assert (HPAY' : 64 * ((kc_pre + 7) / 8) = pay kc_pre - 32) by (unfold pay, kbc; lia).
  rewrite HPAY.
  rewrite HPAY'.
  rewrite ?Z.add_0_r.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 0 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn0.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 1 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn1.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 2 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn2.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 3 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn3.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 4 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn4.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 5 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn5.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 6 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn6.
  pose proof (win_bound gg nc_pre kc_pre n (zmin 7 (n - 1)) g_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zmin; lia) ltac:(unfold zmin; lia) ltac:(lia) ltac:(lia)) as Wn7.
  assert (Z0 : zmin 0 (n - 1) = 0) by (unfold zmin; lia). rewrite Z0 in Wn0.
  split_pure.
  all: first [ (fin3 ltac:(idtac)) | idtac ].
  all: try exact (derivable1_refl _).
  all: try lia.
"""

HAND['entail_wit_35'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 0) by (destruct PreH11 as [[? ?] | [? ?]]; [ assumption | congruence ]).
  sep_apply slot_to_undef.
  quot2div. rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  split_pure.
  all: first [ assumption | lia | fin_sp ].
"""

HAND['entail_wit_37'] = """
  unfold @NAME@. right. intros.
  kpre.
  rewrite Z.sub_diag. rewrite ?Z.mul_0_r, ?Z.add_0_r.
  unfold out_pfx.
  match goal with |- context [sublist 0 0 ?l] => rewrite (Zsublist_nil l 0 0) by lia end.
  rewrite UCharArray.full_empty.
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  subst out.
  split_pure.
  all: first [ assumption | lia | reflexivity | idtac ].
  all: try entailer!.
"""

HAND['entail_wit_47_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  kpre.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  pose proof (ref_blk_hdr g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 Hex0 gg nb Hggr Hnbr ltac:(rewrite HO0; exact HNT2)) as Hhdr.
  pose proof (ref_blk_tile g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 Hex0 gg nb Hggr Hnbr) as Htile.
  rewrite <- HNB, <- HBLK in Hhdr, Htile.
  assert (Hrows : rows_of nc_pre nb = n) by (unfold rows_of; rewrite Z.min_r; lia).
  rewrite Hrows in Hhdr, Htile.
  replace (gg * nc_pre + nb * 8) with (gg * nc_pre + (nc_pre - n)) in Hhdr, Htile by lia.
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 0 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre) in Htile by (replace (Z.min 0 (n - 1)) with 0 by lia; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 1 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 1 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 2 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 2 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 3 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 3 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 4 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 4 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 5 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 5 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 6 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 6 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  replace ((gg * nc_pre + (nc_pre - n) + Z.min 7 (n - 1)) * kc_pre) with (gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + zmin 7 (n - 1) * kc_pre) in Htile by (unfold zmin; ring).
  rewrite <- Htile.
  rewrite <- Hhdr.
  pose proof (Z.div_mod (nc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (nc_pre + 7) 8 ltac:(lia)) as B1.
  assert (HNBn : NBv = nb + 1) by lia.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv) by (unfold zmin; apply Z.min_l; lia).
  rewrite HDz.
  rewrite HPAY.
  replace (64 * ((kc_pre + 7) / 8)) with (pay kc_pre - 32) by (unfold pay, kbc; lia).
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv) by (rewrite HNT2; apply ref_len; assumption).
  assert (Hgap : forall p, (gg * NBv + nb) * BLKv + pay kc_pre <= p < Z.min ((gg * NBv + nb) * BLKv + BLKv) NTv ->
     Znth p (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 = Znth p O0 0).
  { intros p Hp.
    pose proof (ref_blk_gap g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hnc1 Hkc1 Hex0 gg nb p Hggr Hnbr) as Hgp0.
    rewrite <- HNB, <- HBLK, <- HNT2 in Hgp0.
    apply Hgp0. replace ((gg * NBv + nb + 1) * BLKv) with ((gg * NBv + nb) * BLKv + BLKv) by ring. exact Hp. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  sep_apply (block_merge ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 _ _ ((gg * NBv + nb) * BLKv) (pay kc_pre) BLKv NTv
     HD0 Hpg HBpay Hbt HRL ltac:(lia) eq_refl eq_refl Hgap).
  assert (HFin : (gg + 1) * NBv * BLKv = (gg * NBv + nb) * BLKv + BLKv) by (rewrite HNBn; ring).
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (Hout : out = ob + (gg * NBv + nb) * BLKv + pay kc_pre) by (unfold pay, kbc; lia).
  assert (HBp : BLKv = pay kc_pre + extra_bytes_pre) by (rewrite HBLK; reflexivity).
  assert (Hwrap : unsigned_last_nbits (unsigned_last_nbits out 64 + extra_bytes_pre) 64 = ob + ((gg + 1) * NBv * BLKv)).
  { rewrite HFin.
    rewrite (unsigned_last_nbits_eq out 64) by (rewrite Hout; lia).
    rewrite (unsigned_last_nbits_eq (out + extra_bytes_pre) 64) by (rewrite Hout; lia).
    rewrite Hout, HBp. lia. }
  assert (Hbq : b = bb + 4 * (hb * (gg + 1) * nc_pre)).
  { match goal with H : b = _ |- _ => rewrite H; ring end. }
  rewrite HFin.
  unfold zmin.
  assert (Hx : (gg + 1) * ((nc_pre + 7) / 8) * (pay kc_pre + extra_bytes_pre) = (gg + 1) * NBv * BLKv) by (rewrite HBp; unfold nblk in HNB; rewrite HNB; reflexivity).
  split_pure.
  all: first [ (fin3 ltac:(first [ exact Hbq | (rewrite Hx; exact Hwrap) ])) | idtac ].
  all: try exact (derivable1_refl _).
  all: try assumption.
"""

HAND['partial_solve_wit_10_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_14_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_15_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_16_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_17_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_18_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_19_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_20_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_21_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_46_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_49_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_54_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_59_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_64_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_67_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_72_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_77_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_85_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_88_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_93_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_98_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_103_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_106_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_111_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_116_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_127_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_128_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_129_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_130_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_131_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_132_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_133_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_134_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_159_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_162_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_167_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_172_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_177_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_180_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_185_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_190_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_198_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_201_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_206_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_211_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_216_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_219_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_224_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['partial_solve_wit_229_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  bndf.
  assert (N3 : 0 <= ofs3 (g_pre - g) nc_pre kc_pre) by (apply ofs3_nn; lia).
  assert (N2 : 0 <= ofs2 (nc_pre - n) kc_pre) by (apply ofs2_nn; lia).
  pose proof (Z.div_mod (b - bb) 4 ltac:(lia)) as Dm4. pose proof (Z.mod_pos_bound (b - bb) 4 ltac:(lia)) as Bm4.
  try (assert (Zm1 : 0 <= zmin 1 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm2 : 0 <= zmin 2 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm3 : 0 <= zmin 3 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm4 : 0 <= zmin 4 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm5 : 0 <= zmin 5 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm6 : 0 <= zmin 6 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  try (assert (Zm7 : 0 <= zmin 7 (n - 1) * kc_pre) by (apply Z.mul_nonneg_nonneg; [ unfold zmin; lia | lia ])).
  fin3 ltac:(lia).
  apply prop_only. lia.
"""

HAND['entail_wit_47_2'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst n.
  replace (nc_pre - 0) with nc_pre in * by lia.
  pose proof (Z.div_mod (nc_pre + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (nc_pre + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod nc_pre 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound nc_pre 8 ltac:(lia)) as B2.
  assert (Hq : nc_pre / 8 = NBv) by lia.
  subst b out.
  unfold ofs2, ofs3 in *.
  rewrite Hq in *.
  assert (HFin : (g_pre - g + 1) * NBv * BLKv = ((g_pre - g) * NBv + NBv) * BLKv) by ring.
  rewrite HFin.
  subst NBv BLKv.
  quot2div.
  split_pure.
  all: first [ ring | idtac ].
  all: try exact (derivable1_refl _).
"""

HAND['entail_wit_48'] = """
  unfold @NAME@. right. intros.
  fixsz. bndf.
  quot2div. unfold ofs2, ofs3 in *.
  assert (Hnk : 1 <= nc_pre * kc_pre) by (pose proof (Z.mul_le_mono_nonneg 1 nc_pre 1 kc_pre ltac:(lia) ltac:(lia)); lia).
  set (P := nc_pre * kc_pre) in *.
  assert (EP : forall a, a * nc_pre * kc_pre = a * P) by (intros; subst P; ring).
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (HP1 : 0 <= (g_pre - g_2) * P) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HP2 : (g_pre - g_2 + 1) * P <= (g_pre - 1) * P) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.mul_add_distr_r in HP2. rewrite Z.mul_sub_distr_r in HP2.
  rewrite EP in Hw.
  assert (Hnb1 : unsigned_last_nbits P 64 = P) by (apply unsigned_last_nbits_eq; lia).
  assert (Hnb2 : unsigned_last_nbits (wb + (g_pre - g_2) * P) 64 = wb + (g_pre - g_2) * P) by (apply unsigned_last_nbits_eq; lia).
  assert (Hnb3 : unsigned_last_nbits (wb + (g_pre - g_2) * P + P) 64 = wb + (g_pre - g_2) * P + P) by (apply unsigned_last_nbits_eq; lia).
  subst weights_2 out_2 b_2.
  rewrite EP in *.
  rewrite Hnb1. rewrite Hnb2. rewrite Hnb3.
  Exists (g_2 - 1).
  replace ((g_pre - (g_2 - 1)) * NBv * BLKv) with ((g_pre - g_2 + 1) * NBv * BLKv) by ring.
  split_pure.
  all: try (first [ assumption | (rewrite EP; ring) | ring | lia | (replace (g_pre - (g_2 - 1)) with (g_pre - g_2 + 1) by ring; assumption) ]).
  all: try exact (derivable1_refl _).
"""

HAND['return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  pose proof PreH11 as Hbnd. unfold bnd_ok in Hbnd.
  destruct Hbnd as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  quot2div. unfold ofs3 in *.
  assert (Hgg : g = 1) by lia. subst g.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; lia. }
  assert (Hz : (g_pre - 1 + 1) * NBv * BLKv = NTv + extra_bytes_pre).
  { rewrite PreH12, PreH13, HNT. ring. }
  unfold zmin. rewrite Hz. rewrite Z.min_r by lia.
  unfold pbuf. rewrite HO0.
  rewrite (sublist_self (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) NTv) by lia.
  rewrite (Zsublist_nil O0 NTv NTv) by lia. rewrite app_nil_r.
  unfold out_buf.
  rewrite HX, HBl.
  apply derivable1_refl.
"""

HAND['entail_wit_28'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 1) by (destruct PreH11 as [[? ?] | [? ?]]; [ congruence | assumption ]).
  pose proof (bwin_from bb Bl hb b g_pre g nc_pre n n Hhb PreH5 PreH6 PreH2 PreH3 ltac:(lia) ltac:(lia) HBl PreH10) as Hwin.
  unfold bwin_ok in Hwin.
  sep_apply (slot_split out n (sublist ((gg * NBv + nb) * BLKv) ((gg * NBv + nb) * BLKv + 32) O0) ltac:(lia)).
  rewrite (sub_sub O0 ((gg * NBv + nb) * BLKv) (4 * n) 32 HD0 ltac:(lia) ltac:(lia)).
  rewrite ?Z.add_0_r.
  assert (Hbb0 : 0 <= b - bb) by lia.
  rewrite (Z.quot_div_nonneg (b - bb) 4 Hbb0 ltac:(lia)).
  rewrite (Z.rem_mod_nonneg (b - bb) 4 Hbb0 ltac:(lia)).
  destruct Hwin as (Hw1 & Hw2 & Hw3).
  split_pure.
  all: first [ assumption | fin_sp ].
"""

HAND['entail_wit_29'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hbb0 : 0 <= b - bb) by lia.
  assert (Hwo : (b - bb) / 4 = gg * nc_pre + (nc_pre - n)).
  { rewrite PreH9. replace (bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * (gg * nc_pre + (nc_pre - n))) by ring.
    rewrite Z.mul_comm. apply Z.div_mul. lia. }
  assert (HSn : 0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  rewrite Hwo in PreH25.
  assert (Hob4 : ob mod 4 = 0) by (rewrite <- (Z.rem_mod_nonneg ob 4 Hob ltac:(lia)); exact PreH26).
  assert (Hex4 : extra_bytes_pre mod 4 = 0) by (first [ exact PreH21 | (rewrite <- (Z.rem_mod_nonneg extra_bytes_pre 4 Hex0 ltac:(lia)); exact PreH21) ]).
  assert (Hout4 : out mod 4 = 0).
  { rewrite PreH8. rewrite Z.add_0_r. apply out_align; [ exact Hob4 | rewrite HBLK; unfold blk, pay, kbc; apply blk_align; exact Hex4 ]. }
  rewrite PreH9.
  sep_apply (bias_split3 bb Bl (1 * (gg * nc_pre + (nc_pre - n) + 0)) n ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply (uc_ui_undef n out ltac:(lia) Hout4).
  entailer!.
"""

HAND['entail_wit_30'] = """
  unfold @NAME@. right. intros.
  kpre.
  rewrite PreH9. rewrite PreH8.
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  unfold hdr_wr.
  set (SS := 1 * (gg * nc_pre + (nc_pre - n))) in *.
  assert (Hnil : sublist SS SS Bl = nil) by (apply Zsublist_nil; lia).
  rewrite Hnil. rewrite UIntArray.full_empty.
  entailer!.
"""

HAND['entail_wit_32'] = """
  unfold @NAME@. left. intros.
  rename nb into ni.
  clear dependent nb_2. clear dependent n_2. clear dependent g_2. clear dependent weights_2. clear dependent w0_2. clear dependent out_2. clear dependent b_2. clear dependent w1_2. clear dependent w2_2. clear dependent w3_2. clear dependent w4_2. clear dependent w5_2. clear dependent w6_2. clear dependent w7_2.
  kpre.
  pose proof (ui_undef_cons (ob + (gg * NBv + nb) * BLKv + ni * 4) (n - ni) ltac:(lia)) as Hc.
  sep_apply Hc.
  fin_sp.
  rewrite PreH12. rewrite PreH11.
  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  replace (ob + (gg * NBv + nb) * BLKv + ni * 4 + 4) with (ob + (gg * NBv + nb) * BLKv + (ni + 1) * 4) by ring.
  entailer!.
"""

HAND['entail_wit_33'] = """
  unfold @NAME@. right. intros.
  rename nb into ni.
  kpre.
  assert (HSn : 0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HE : Znth ni (sublist (1 * (gg * nc_pre + (nc_pre - n) + 0)) (1 * (gg * nc_pre + (nc_pre - n) + 0) + n) Bl) 0 = Znth (1 * (gg * nc_pre + (nc_pre - n) + 0) + ni) Bl 0).
  { rewrite Znth_sublist by lia. f_equal. lia. }
  rewrite HE. entailer!.
"""

HAND['entail_wit_34'] = """
  unfold @NAME@. right. intros.
  rename nb_2 into ni. rename n_2 into n. rename g_2 into g. rename weights_2 into weights. rename w0_2 into w0. rename out_2 into out. rename b_2 into b.
  rename w1_2 into w1. rename w2_2 into w2. rename w3_2 into w3. rename w4_2 into w4. rename w5_2 into w5. rename w6_2 into w6. rename w7_2 into w7.
  kpre.
  assert (HSn : 0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hbb0 : 0 <= b - bb) by lia.
  assert (Hwo : (b - bb) / 4 = gg * nc_pre + (nc_pre - n)).
  { rewrite PreH14. replace (bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * (gg * nc_pre + (nc_pre - n))) by ring.
    rewrite Z.mul_comm. apply Z.div_mul. lia. }
  assert (HSl : 1 * (gg * nc_pre + (nc_pre - n) + 0) + n <= Zlength Bl) by (rewrite <- Hwo in *; lia).
  assert (Hout : out = ob + (gg * NBv + nb) * BLKv) by lia.
  rewrite Hout.
  sep_apply (hdr_wr_snoc (ob + (gg * NBv + nb) * BLKv) ni (sublist (1 * (gg * nc_pre + (nc_pre - n) + 0)) (1 * (gg * nc_pre + (nc_pre - n) + 0) + ni) Bl)
     (Znth (1 * (gg * nc_pre + (nc_pre - n) + 0) + ni) Bl 0) ltac:(rewrite Zlength_sublist; lia)).
  Exists g. Exists n.
  split_pure.
  all: try assumption.
  all: try lia.
  2: { rewrite (Z.rem_mod_nonneg (nc_pre - n) 8 ltac:(lia) ltac:(lia)). assumption. }
  2: { replace (bb + 4 * (1 * ((g_pre - g) * nc_pre + (nc_pre - n) + 0))) with b by (rewrite PreH14; reflexivity). assumption. }
  2: { replace (bb + 4 * (1 * ((g_pre - g) * nc_pre + (nc_pre - n) + 0))) with b by (rewrite PreH14; reflexivity).
       rewrite (Z.rem_mod_nonneg (b - bb) 4 Hbb0 ltac:(lia)). assumption. }
  2: { replace (bb + 4 * (1 * ((g_pre - g) * nc_pre + (nc_pre - n) + 0))) with b by (rewrite PreH14; reflexivity).
       rewrite (Z.quot_div_nonneg (b - bb) 4 Hbb0 ltac:(lia)). assumption. }
  rewrite PreH14.
  replace (1 * (gg * nc_pre + (nc_pre - n) + 0) + (ni + 1)) with (1 * (gg * nc_pre + (nc_pre - n) + 0) + ni + 1) by ring.
  rewrite (sub_snoc Bl (1 * (gg * nc_pre + (nc_pre - n) + 0)) ni ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (n - (ni + 1)) with (n - ni - 1) by ring.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  entailer!.
"""

HAND['entail_wit_36_2'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 0) by assumption. subst hb.
  subst out.
  rewrite x86_zero_store.
  rewrite hdr_val_zero by reflexivity.
  assert (Eb : b = bb + 4 * (0 * (gg * nc_pre + (nc_pre - n) + n))) by (rewrite PreH9; ring).
  unfold hdr_out, hdr_done.
  unfold gg in *.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in *.
  rewrite Z.sub_diag. rewrite UCharArray.undef_full_empty.
  split_pure.
  all: first [ assumption | (rewrite <- PreH12, <- PreH13; lia) | (right; split; [ reflexivity | lia ]) | idtac ].
  all: rewrite ?Z.add_0_r, ?Z.mul_1_r in *.
  all: try (replace (8 * 4) with 32 by lia).
  all: try entailer!.
"""

HAND['entail_wit_36_1'] = """
  unfold @NAME@. right. intros.
  rename nb_2 into ni.
  clear dependent n_2. clear dependent g_2. clear dependent weights_2. clear dependent w0_2. clear dependent out_2. clear dependent b_2. clear dependent w1_2. clear dependent w2_2. clear dependent w3_2. clear dependent w4_2. clear dependent w5_2. clear dependent w6_2. clear dependent w7_2.
  clear dependent nb.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 1) by assumption. subst hb.
  assert (Hni : ni = n) by lia. subst ni.
  rewrite Z.sub_diag. rewrite UIntArray.undef_full_empty.
  assert (HSn : 0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hbb0 : 0 <= b - bb) by lia.
  assert (Hwo : (b - bb) / 4 = gg * nc_pre + (nc_pre - n)).
  { rewrite PreH12. replace (bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * (gg * nc_pre + (nc_pre - n))) by ring.
    rewrite Z.mul_comm. apply Z.div_mul. lia. }
  assert (HSl : gg * nc_pre + (nc_pre - n) + n <= Zlength Bl) by (rewrite <- Hwo in *; lia).
  assert (Hout : out = ob + (gg * NBv + nb) * BLKv) by lia.
  rewrite ?Z.mul_1_l, ?Z.add_0_r in *.
  sep_apply (hdr_wr_to_uc (ob + (gg * NBv + nb) * BLKv) n (sublist (gg * nc_pre + (nc_pre - n)) (gg * nc_pre + (nc_pre - n) + n) Bl) ltac:(rewrite Zlength_sublist; lia)).
  pose proof (bias_merge3 bb Bl (gg * nc_pre + (nc_pre - n)) n ltac:(lia) ltac:(lia) ltac:(lia)) as Hm3.
  rewrite ?Z.mul_0_l, ?Z.add_0_r in Hm3.
  sep_apply Hm3.
  unfold hdr_keep, hdr_done.
  assert (HHv : hdr_val 1 Bl (gg * nc_pre + (nc_pre - n)) n (sublist ((gg * NBv + nb) * BLKv) ((gg * NBv + nb) * BLKv + 32) O0)
     = bytes_of_words (sublist (gg * nc_pre + (nc_pre - n)) (gg * nc_pre + (nc_pre - n) + n) Bl) ++
       sublist ((gg * NBv + nb) * BLKv + 4 * n) ((gg * NBv + nb) * BLKv + 32) O0).
  { rewrite hdr_val_split.
    - rewrite (sub_sub O0 ((gg * NBv + nb) * BLKv) (4 * n) 32 HD0 ltac:(lia) ltac:(lia)). reflexivity.
    - lia.
    - lia.
    - lia.
    - lia.
    - rewrite Zlength_sublist by lia. lia. }
  rewrite HHv.
  sep_apply (uc_merge_m (ob + (gg * NBv + nb) * BLKv) (ob + (gg * NBv + nb) * BLKv + 4 * n * 1) (4 * n) (32 - 4 * n) 32
     (bytes_of_words (sublist (gg * nc_pre + (nc_pre - n)) (gg * nc_pre + (nc_pre - n) + n) Bl))
     (sublist ((gg * NBv + nb) * BLKv + 4 * n) ((gg * NBv + nb) * BLKv + 32) O0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  split_pure.
  all: first [ (fin3 ltac:(first [ (rewrite <- PreH15, <- PreH16; lia) | (right; split; [ reflexivity | lia ]) ])) | idtac ].
  2: { assert (Hb0 : b <> 0) by (destruct PreH13 as [[? ?] | [? ?]]; [ congruence | assumption ]).
       right. split; [ reflexivity | lia ]. }
  rewrite Hout. replace (8 * 4 * 1) with (32 * 1) by lia.
  entailer!.
"""

HAND['safe_entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  prop_apply (UCharArray.full_Zlength b m T). Intros.
  rewrite PreH4.
  sep_apply (uc_split3 b m T ii n_pre ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
"""

HAND['safe_return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  assert (Hi : i = n_pre) by lia. subst i.
  rewrite (le_word_sub T ii n_pre n_pre ltac:(lia) ltac:(lia) ltac:(lia)) in PreH8.
  rewrite PreH5.
  sep_apply (uc_merge3 b m T ii n_pre ltac:(lia) ltac:(lia) ltac:(lia) PreH9).
  entailer!.
"""

HAND['safe_entail_wit_2'] = """
  unfold @NAME@. right. intros.
  unfold le_word. simpl. entailer!.
"""

HAND['safe_entail_wit_3'] = """
  unfold @NAME@. left. intros.
  fixsz.
  prop_apply (uc_full_facts address_pre n_pre (sublist ii (ii + n_pre) T)). Intros.
  match goal with H : Forall _ _ /\\ _ |- _ => destruct H as [HF _] end.
  assert (Hl : Z.lor value_2 (unsigned_last_nbits (Z.shiftl (Znth i (sublist ii (ii + n_pre) T) 0) (i * 8)) 64) = le_word (sublist ii (ii + n_pre) T) 0 (i + 1)).
  { rewrite PreH8. apply lor_step; [ lia | lia | apply bytes_znth; exact HF ]. }
  split_pure.
  all: first [ (fin3 ltac:(first [ exact Hl | idtac ])) | idtac ].
  all: try exact (derivable1_refl _).
  all: try assumption.
  all: try lia.
  entailer!.
"""
