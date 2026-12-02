"""Hand-written proofs of the VCs of the RVV x8c8 units, keyed by the VC name without the 'xnn_x8c8_' / kernel prefix.
Placeholders: @N@ = lanes of a u8m1 register (VLEN/8), @NAME@ = the full VC name.  Everything else is generic."""

HAND = {}

HAND['pack_row__rvv_return_wit_1'] = """
  unfold @NAME@. left. intros.
  prop_apply (uc_full_facts b n X). Intros.
  destruct H as [HX HL].
  rewrite (row_vsseg @N@ X T (w_pre - b) vl_pre HX ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
"""

HAND['pack_row_tail__rvv_return_wit_1'] = """
  unfold @NAME@. left. intros.
  prop_apply (uc_full_facts b n X). Intros.
  destruct H as [HX HL].
  unfold tail_out.
  rewrite (tail_row_vse X T (w_pre - b) n r_pre ltac:(lia) ltac:(lia) ltac:(lia) HL ltac:(lia)).
  entailer!.
"""

HAND['copy_bias__rvv_entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz. unfold bwin_ok in *. destruct PreH3 as [H1 [H2 H3]].
  replace (nwords_pre * 4) with (4 * nwords_pre) by lia.
  rewrite Z.rem_mod_nonneg by lia. rewrite Z.quot_div_nonneg by lia.
  entailer!.
"""

HAND['copy_bias__rvv_return_wit_1'] = """
  unfold @NAME@. left. intros.
  prop_apply (uint_full_facts bb nn W). Intros.
  rewrite Z.quot_div_nonneg in * by lia.
  fixsz. unfold hdr_out.
  assert (Hoff : 0 <= (b_pre - bb) / 4) by (apply Z.div_pos; lia).
  rewrite (bias_vse W T ((b_pre - bb) / 4) nn nwords_pre ltac:(lia) Hoff ltac:(lia) H ltac:(lia)).
  replace (nwords_pre * 4) with (4 * nwords_pre) by lia.
  entailer!.
"""

HAND['pack_k__rvv_return_wit_1'] = """
  unfold @NAME@. left. intros.
  fixsz. subst n.
  rewrite Z.quot_div_nonneg in * by lia.
  destruct (kc_split kc_pre kgroups r ltac:(lia) PreH3 PreH4) as [Hc [Hr8 [_ [_ Hq]]]].
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (Hkc1 : (kc_pre + 7) / 8 = kgroups + 1) by (rewrite Hq; destruct (Z.eqb_spec r 0); [lia | reflexivity]).
  assert (Hn : unsigned_last_nbits (8 * kgroups) 64 = 8 * kgroups).
  { apply unsigned_last_nbits_eq. lia. }
  rewrite Hn.
  rewrite Hkc1.
  replace (64 * (kgroups + 1)) with (64 * kgroups + 64) by lia.
  replace (w0_pre + 8 * kgroups * 1 - b) with (w0_pre - b + 8 * kgroups) by lia.
  replace (w1_pre + 8 * kgroups * 1 - b) with (w1_pre - b + 8 * kgroups) by lia.
  replace (w2_pre + 8 * kgroups * 1 - b) with (w2_pre - b + 8 * kgroups) by lia.
  replace (w3_pre + 8 * kgroups * 1 - b) with (w3_pre - b + 8 * kgroups) by lia.
  replace (w4_pre + 8 * kgroups * 1 - b) with (w4_pre - b + 8 * kgroups) by lia.
  replace (w5_pre + 8 * kgroups * 1 - b) with (w5_pre - b + 8 * kgroups) by lia.
  replace (w6_pre + 8 * kgroups * 1 - b) with (w6_pre - b + 8 * kgroups) by lia.
  replace (w7_pre + 8 * kgroups * 1 - b) with (w7_pre - b + 8 * kgroups) by lia.
  pose proof (pack_k8_tail X kc_pre kgroups r (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)
    ltac:(lia) ltac:(lia) ltac:(lia)) as Ptile.
  assert (Ho : forall oi, In oi ((w0_pre - b) :: (w1_pre - b) :: (w2_pre - b) :: (w3_pre - b) :: (w4_pre - b) :: (w5_pre - b) :: (w6_pre - b) :: (w7_pre - b) :: nil) ->
     0 <= oi /\ oi + kc_pre <= Zlength X).
  { intros oi Hin. simpl in Hin. destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; split; lia. }
  specialize (Ptile Ho).
  sep_apply (merge_tail8 out_pre o kgroups (sublist 0 (64 * kgroups) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b))) (tail_row r (sublist (w0_pre - b + 8 * kgroups) (w0_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w1_pre - b + 8 * kgroups) (w1_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w2_pre - b + 8 * kgroups) (w2_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w3_pre - b + 8 * kgroups) (w3_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w4_pre - b + 8 * kgroups) (w4_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w5_pre - b + 8 * kgroups) (w5_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w6_pre - b + 8 * kgroups) (w6_pre - b + 8 * kgroups + r) X)) (tail_row r (sublist (w7_pre - b + 8 * kgroups) (w7_pre - b + 8 * kgroups + r) X)) ltac:(lia) ltac:(lia)).
  rewrite <- Ptile.
  entailer!.
"""

HAND['pack_k__rvv_return_wit_2'] = """
  unfold @NAME@. left. intros.
  fixsz. subst n d_2.
  rewrite Z.quot_div_nonneg in * by lia.
  destruct (kc_split kc_pre kgroups 0 ltac:(lia) ltac:(lia) PreH6) as [Hc [Hr8 [_ [_ Hq]]]].
  simpl in Hq.
  rewrite Hq.
  replace (64 * kgroups - 64 * kgroups) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (out_pre + 64 * kgroups * 1))).
  rewrite (sublist_self (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)) (64 * kgroups)).
  2: { rewrite Zlength_pack_k8 by lia. unfold kbc. rewrite Hq. lia. }
  unfold out_pfx, kout.
  entailer!.
"""

HAND['pack_k__rvv_entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz. unfold out_pfx.
  replace (64 * 0) with 0 by lia.
  replace (0 * 1) with 0 by lia.
  rewrite Z.add_0_r. rewrite Zsublist_nil by lia.
  rewrite Z.sub_0_r.
  rewrite (UCharArray.full_empty out_pre 0).
  rewrite Z.quot_div_nonneg in * by lia.
  entailer!.
  all: try (apply Z.shiftr_nonneg; lia).
  all: try (pose proof (Z.div_mod (kc_pre+7) 8 ltac:(lia)) as H1; pose proof (Z.mod_pos_bound (kc_pre+7) 8 ltac:(lia)) as H2; lia).
"""

HAND['pack_k__rvv_entail_wit_5'] = """
  unfold @NAME@. right. intros.
  fixsz. subst d n.
  rewrite Z.quot_div_nonneg in * by lia.
  destruct (kc_split kc_pre kgroups (Z.land kc_pre 7) ltac:(lia) eq_refl PreH6) as [Hc [Hr8 [_ [_ Hq]]]].
  assert (Hkc1 : (kc_pre + 7) / 8 = kgroups + 1) by (rewrite Hq; destruct (Z.eqb_spec (Z.land kc_pre 7) 0); [lia | reflexivity]).
  rewrite Hkc1.
  replace (64 * (kgroups + 1) - 64 * kgroups) with 64 by lia.
  sep_apply (undef_split8 (out_pre + 64 * kgroups * 1)).
  entailer!; try lia.
"""

HAND['pack_k__rvv_entail_wit_3'] = """
  unfold @NAME@. right. intros.
  fixsz. subst n.
  rewrite Z.quot_div_nonneg in * by lia.
  destruct (kc_split kc_pre kgroups (Z.land kc_pre 7) ltac:(lia) eq_refl PreH10) as [Hc [Hr8 [_ [_ Hq]]]].
  assert (Hkb : kgroups <= (kc_pre + 7) / 8) by (rewrite Hq; destruct (Z.eqb_spec (Z.land kc_pre 7) 0); lia).
  sep_apply (uu_split (out_pre + 64 * d * 1) (out_pre + (64 * d + 64 * retval) * 1) (64 * retval) (64 * ((kc_pre + 7) / 8) - 64 * d - 64 * retval)
     (64 * ((kc_pre + 7) / 8) - 64 * d) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (sliced_undef8 retval (out_pre + 64 * d * 1) ltac:(lia)).
  replace (out_pre + 64 * d * 1 + 8) with (out_pre + (64 * d + 8) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 16) with (out_pre + (64 * d + 16) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 24) with (out_pre + (64 * d + 24) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 32) with (out_pre + (64 * d + 32) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 40) with (out_pre + (64 * d + 40) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 48) with (out_pre + (64 * d + 48) * 1) by lia.
  replace (out_pre + 64 * d * 1 + 56) with (out_pre + (64 * d + 56) * 1) by lia.
  unfold win_ok.
  entailer!; try lia.
  - right. lia.
"""

HAND['pack_k__rvv_entail_wit_4'] = """
  unfold @NAME@. left. intros.
  fixsz. subst n.
  rewrite Z.quot_div_nonneg in * by lia.
  destruct (kc_split kc_pre kgroups_2 (Z.land kc_pre 7) ltac:(lia) eq_refl PreH16) as [Hc [Hr8 [_ [_ Hq]]]].
  assert (Hkb : kgroups_2 <= (kc_pre + 7) / 8) by (rewrite Hq; destruct (Z.eqb_spec (Z.land kc_pre 7) 0); lia).
  unfold win_ok in PreH2, PreH3, PreH4, PreH5, PreH6, PreH7, PreH8, PreH9.
  destruct PreH2 as [W0a W0b]. destruct PreH3 as [W1a W1b]. destruct PreH4 as [W2a W2b]. destruct PreH5 as [W3a W3b].
  destruct PreH6 as [W4a W4b]. destruct PreH7 as [W5a W5b]. destruct PreH8 as [W6a W6b]. destruct PreH9 as [W7a W7b].
  replace (w0_pre + 8 * d_2 * 1 - b) with (w0_pre - b + 8 * d_2) by lia.
  replace (w1_pre + 8 * d_2 * 1 - b) with (w1_pre - b + 8 * d_2) by lia.
  replace (w2_pre + 8 * d_2 * 1 - b) with (w2_pre - b + 8 * d_2) by lia.
  replace (w3_pre + 8 * d_2 * 1 - b) with (w3_pre - b + 8 * d_2) by lia.
  replace (w4_pre + 8 * d_2 * 1 - b) with (w4_pre - b + 8 * d_2) by lia.
  replace (w5_pre + 8 * d_2 * 1 - b) with (w5_pre - b + 8 * d_2) by lia.
  replace (w6_pre + 8 * d_2 * 1 - b) with (w6_pre - b + 8 * d_2) by lia.
  replace (w7_pre + 8 * d_2 * 1 - b) with (w7_pre - b + 8 * d_2) by lia.
  replace (out_pre + (64 * d_2 + 8) * 1) with (out_pre + 64 * d_2 * 1 + 8) by lia.
  replace (out_pre + (64 * d_2 + 16) * 1) with (out_pre + 64 * d_2 * 1 + 16) by lia.
  replace (out_pre + (64 * d_2 + 24) * 1) with (out_pre + 64 * d_2 * 1 + 24) by lia.
  replace (out_pre + (64 * d_2 + 32) * 1) with (out_pre + 64 * d_2 * 1 + 32) by lia.
  replace (out_pre + (64 * d_2 + 40) * 1) with (out_pre + 64 * d_2 * 1 + 40) by lia.
  replace (out_pre + (64 * d_2 + 48) * 1) with (out_pre + 64 * d_2 * 1 + 48) by lia.
  replace (out_pre + (64 * d_2 + 56) * 1) with (out_pre + 64 * d_2 * 1 + 56) by lia.
  assert (Ho : forall oi, In oi ((w0_pre - b) :: (w1_pre - b) :: (w2_pre - b) :: (w3_pre - b) :: (w4_pre - b) :: (w5_pre - b) :: (w6_pre - b) :: (w7_pre - b) :: nil) ->
     0 <= oi /\ oi + kc_pre <= Zlength X).
  { intros oi Hin. simpl in Hin. destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; split; lia. }
  pose proof (pack_k8_slice X kc_pre d_2 vl (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)
    ltac:(lia) ltac:(lia) ltac:(lia) Ho) as Hsl.
  assert (Z0 : Zlength (sublist (w0_pre - b + 8 * d_2) (w0_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z1 : Zlength (sublist (w1_pre - b + 8 * d_2) (w1_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z2 : Zlength (sublist (w2_pre - b + 8 * d_2) (w2_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z3 : Zlength (sublist (w3_pre - b + 8 * d_2) (w3_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z4 : Zlength (sublist (w4_pre - b + 8 * d_2) (w4_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z5 : Zlength (sublist (w5_pre - b + 8 * d_2) (w5_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z6 : Zlength (sublist (w6_pre - b + 8 * d_2) (w6_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  assert (Z7 : Zlength (sublist (w7_pre - b + 8 * d_2) (w7_pre - b + 8 * d_2 + 8 * vl) X) = 8 * vl) by (rewrite Zlength_sublist by lia; lia).
  sep_apply (join8_vc (out_pre + 64 * d_2 * 1) vl (sublist (w0_pre - b + 8 * d_2) (w0_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w1_pre - b + 8 * d_2) (w1_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w2_pre - b + 8 * d_2) (w2_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w3_pre - b + 8 * d_2) (w3_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w4_pre - b + 8 * d_2) (w4_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w5_pre - b + 8 * d_2) (w5_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w6_pre - b + 8 * d_2) (w6_pre - b + 8 * d_2 + 8 * vl) X) (sublist (w7_pre - b + 8 * d_2) (w7_pre - b + 8 * d_2 + 8 * vl) X) ltac:(lia) Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7).
  rewrite <- Hsl.
  unfold out_pfx.
  sep_apply (uc_merge_m out_pre (out_pre + 64 * d_2 * 1) (64 * d_2) (64 * vl) (64 * (d_2 + vl)) (sublist 0 (64 * d_2) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)))
     (sublist (64 * d_2) (64 * (d_2 + vl)) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)))
     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite <- (sublist_split 0 (64 * (d_2 + vl)) (64 * d_2)) by (try rewrite Zlength_pack_k8 by lia; unfold kbc; lia).
  replace (out_pre + (64 * d_2 + 64 * vl) * 1) with (out_pre + 64 * (d_2 + vl) * 1) by lia.
  replace (64 * ((kc_pre + 7) / 8) - 64 * d_2 - 64 * vl) with (64 * ((kc_pre + 7) / 8) - 64 * (d_2 + vl)) by lia.
  unfold out_pfx.
  Exists kgroups_2. Exists (d_2 + vl).
  entailer!.
  all: try (apply unsigned_last_nbits_eq; lia).
  all: try lia.
"""

HAND['partial_solve_wit_12_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  entailer!. all: try lia.
"""
HAND['partial_solve_wit_16_pure'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  entailer!. all: try lia.
"""

HAND['entail_wit_10_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_10_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_11_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_11_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_12_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_12_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_13_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_13_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_14_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_14_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_15_1'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_15_2'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['entail_wit_16'] = """
  unfold @NAME@. right. ptrclamp.
"""

HAND['partial_solve_wit_12'] = """
  unfold @NAME@. intros Hp. unfold @NAME@_aux. intros.
  fixsz. kbound. quot2div.
  entailer!. all: try lia.
"""
HAND['partial_solve_wit_16'] = """
  unfold @NAME@. intros Hp. unfold @NAME@_aux. intros.
  fixsz. kbound. quot2div.
  entailer!. all: try lia.
"""

HAND['entail_wit_9'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  unfold ofs2, ofs3 in *.
  pose proof PreH12 as Hbnd. unfold bnd_ok in Hbnd.
  destruct Hbnd as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  assert (Hnb : nc_pre - n_2 = 8 * ((nc_pre - n_2) / 8)) by (clear - PreH4; pose proof (Z.div_mod (nc_pre - n_2) 8 ltac:(lia)); lia).
  set (nb := (nc_pre - n_2) / 8) in *.
  set (gg := g_pre - g_2) in *.
  assert (Hg1 : 1 <= g_pre) by lia.
  assert (Hnc1 : 1 <= nc_pre) by lia.
  assert (Hkc1 : 1 <= kc_pre) by lia.
  assert (HNB : NBv = nblk nc_pre) by (unfold nblk; exact PreH13).
  assert (HBLK : BLKv = blk kc_pre extra_bytes_pre) by (unfold blk, pay, kbc; exact PreH14).
  assert (HPAY : 32 + 64 * ((kc_pre + 7) / 8) = pay kc_pre) by (unfold pay, kbc; reflexivity).
  assert (HNT2 : NTv = total g_pre nc_pre kc_pre extra_bytes_pre).
  { unfold total. rewrite <- HNB, <- HBLK. rewrite HNT. rewrite HNB, HBLK. unfold nblk, blk, pay, kbc. reflexivity. }
  assert (Hnbr : 0 <= nb < nblk nc_pre).
  { unfold nblk. split.
    - subst nb. apply Z.div_pos; lia.
    - assert (nb + 1 <= (nc_pre + 7) / 8) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hggr : 0 <= gg < g_pre) by (subst gg; lia).
  pose proof (ref_blk_hdr g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr ltac:(rewrite HO0; exact HNT2)) as Hhdr.
  pose proof (ref_blk_tile g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr) as Htile.
  rewrite <- HNB, <- HBLK in Hhdr, Htile.
  assert (Hrows : rows_of nc_pre nb = 8) by (unfold rows_of; apply Z.min_l; lia).
  rewrite Hrows in Hhdr, Htile.
  replace (gg * nc_pre + nb * 8) with (gg * nc_pre + (nc_pre - n_2)) in Hhdr, Htile by lia.
  assert (Hm : forall i, 0 <= i <= 7 -> Z.min i (8 - 1) = i) by (intros; apply Z.min_l; lia).
  rewrite (Hm 0), (Hm 1), (Hm 2), (Hm 3), (Hm 4), (Hm 5), (Hm 6), (Hm 7) in Htile by lia.
  assert (E0 : w0_2 - wb = (gg * nc_pre + (nc_pre - n_2) + 0) * kc_pre) by (rewrite PreH8; ring).
  assert (E1 : w1 - wb = (gg * nc_pre + (nc_pre - n_2) + 1) * kc_pre) by (rewrite PreH21, PreH8; ring).
  assert (E2 : w2 - wb = (gg * nc_pre + (nc_pre - n_2) + 2) * kc_pre) by (rewrite PreH22, PreH8; ring).
  assert (E3 : w3 - wb = (gg * nc_pre + (nc_pre - n_2) + 3) * kc_pre) by (rewrite PreH23, PreH8; ring).
  assert (E4 : w4 - wb = (gg * nc_pre + (nc_pre - n_2) + 4) * kc_pre) by (rewrite PreH24, PreH8; ring).
  assert (E5 : w5 - wb = (gg * nc_pre + (nc_pre - n_2) + 5) * kc_pre) by (rewrite PreH25, PreH8; ring).
  assert (E6 : w6 - wb = (gg * nc_pre + (nc_pre - n_2) + 6) * kc_pre) by (rewrite PreH26, PreH8; ring).
  assert (E7 : w7 - wb = (gg * nc_pre + (nc_pre - n_2) + 7) * kc_pre) by (rewrite PreH27, PreH8; ring).
  rewrite E0, E1, E2, E3, E4, E5, E6, E7.
  rewrite <- Htile.
  rewrite <- Hhdr.
  pose proof (blk_total g_pre nc_pre kc_pre extra_bytes_pre Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr) as Hbt.
  rewrite <- HNB, <- HBLK, <- HNT2 in Hbt.
  pose proof (PAY_ge 0 kc_pre 0 Hkc1) as Hpg.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv).
  { unfold zmin. apply Z.min_l. lia. }
  rewrite HDz.
  rewrite HPAY.
  replace (64 * ((kc_pre + 7) / 8)) with (pay kc_pre - 32) by (unfold pay, kbc; lia).
  rewrite PreH9.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; assumption. }
  assert (Hgap : forall p, (gg * NBv + nb) * BLKv + pay kc_pre <= p < Z.min ((gg * NBv + nb) * BLKv + BLKv) NTv ->
     Znth p (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 = Znth p O0 0).
  { intros p Hp.
    pose proof (ref_blk_gap g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hnc1 Hkc1 PreH18 gg nb p Hggr Hnbr) as Hgp0.
    rewrite <- HNB, <- HBLK, <- HNT2 in Hgp0.
    apply Hgp0. replace ((gg * NBv + nb + 1) * BLKv) with ((gg * NBv + nb) * BLKv + BLKv) by ring. exact Hp. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  assert (HNBp : 1 <= NBv) by (rewrite PreH13; apply Z.div_le_lower_bound; lia).
  assert (HD0 : 0 <= (gg * NBv + nb) * BLKv).
  { apply Z.mul_nonneg_nonneg; [ | lia ].
    apply Z.add_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | lia ]. }
  sep_apply (block_merge_vc ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 _ _ ((gg * NBv + nb) * BLKv) (pay kc_pre) BLKv NTv
     HD0 Hpg HBpay Hbt HRL ltac:(lia) eq_refl eq_refl Hgap).
  assert (Hnb1 : (nc_pre - (n_2 - 8)) / 8 = nb + 1).
  { clear - Hnb PreH2. pose proof (Z.div_mod (nc_pre - (n_2 - 8)) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (nc_pre - (n_2 - 8)) 8 ltac:(lia)). lia. }
  Exists g_2. Exists (n_2 - 8).
  rewrite Hnb1.
  unfold zmin.
  replace ((gg * NBv + (nb + 1)) * BLKv) with ((gg * NBv + nb) * BLKv + BLKv) by ring.
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (Hret : retval = ob + (gg * NBv + nb) * BLKv + pay kc_pre).
  { rewrite PreH1, PreH9. unfold pay, kbc. lia. }
  assert (Hnb8 : nc_pre - (n_2 - 8) = 8 * (nb + 1)) by lia.
  assert (Hmod : (nc_pre - (n_2 - 8)) mod 8 = 0) by (rewrite Hnb8, Z.mul_comm; apply Z.mod_mul; lia).
  assert (Hrem : Z.rem (nc_pre - (n_2 - 8)) 8 = 0) by (rewrite Z.rem_mod_nonneg by lia; exact Hmod).
  assert (Eb : b_2 = bb + 4 * (hb * (gg * nc_pre + (nc_pre - (n_2 - 8)) + 0))) by (rewrite PreH10; ring).
  assert (Ew : w7 + kc_pre * 1 = wb + gg * nc_pre * kc_pre + (nc_pre - (n_2 - 8)) * kc_pre) by (rewrite PreH27, PreH8; ring).
  assert (Hwrap : unsigned_last_nbits (unsigned_last_nbits retval 64 + extra_bytes_pre) 64 = ob + ((gg * NBv + nb) * BLKv + BLKv) + 0).
  { rewrite (unsigned_last_nbits_eq retval 64) by (rewrite Hret; lia).
    rewrite (unsigned_last_nbits_eq (retval + extra_bytes_pre) 64) by (rewrite Hret; lia).
    rewrite Hret. rewrite PreH14 in *. unfold pay, kbc in *. lia. }
  unfold gg in *.
  split_pure.
  all: try exact (derivable1_refl _).
  all: first [ assumption | lia | (unfold pay, kbc in *; lia) | (rewrite <- Eb; assumption) | idtac ].


"""

HAND['entail_wit_21_1'] = """
  unfold @NAME@. right. intros.
  fixsz. kbound. quot2div.
  unfold ofs2, ofs3 in *.
  pose proof PreH12 as Hbnd. unfold bnd_ok in Hbnd.
  destruct Hbnd as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  assert (Hnb : nc_pre - n = 8 * ((nc_pre - n) / 8)) by (clear - PreH4; pose proof (Z.div_mod (nc_pre - n) 8 ltac:(lia)); lia).
  set (nb := (nc_pre - n) / 8) in *.
  set (gg := g_pre - g) in *.
  assert (Hg1 : 1 <= g_pre) by lia.
  assert (Hnc1 : 1 <= nc_pre) by lia.
  assert (Hkc1 : 1 <= kc_pre) by lia.
  assert (HNB : NBv = nblk nc_pre) by (unfold nblk; exact PreH13).
  assert (HBLK : BLKv = blk kc_pre extra_bytes_pre) by (unfold blk, pay, kbc; exact PreH14).
  assert (HPAY : 32 + 64 * ((kc_pre + 7) / 8) = pay kc_pre) by (unfold pay, kbc; reflexivity).
  assert (HNT2 : NTv = total g_pre nc_pre kc_pre extra_bytes_pre).
  { unfold total. rewrite <- HNB, <- HBLK. rewrite HNT. rewrite HNB, HBLK. unfold nblk, blk, pay, kbc. reflexivity. }
  assert (HNBn : NBv = nb + 1).
  { rewrite PreH13. clear - Hnb PreH44 PreH45. pose proof (Z.div_mod (nc_pre + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (nc_pre + 7) 8 ltac:(lia)). lia. }
  assert (Hnbr : 0 <= nb < nblk nc_pre).
  { unfold nblk. rewrite <- PreH13. rewrite HNBn. split; [ | lia ]. subst nb. apply Z.div_pos; lia. }
  assert (Hggr : 0 <= gg < g_pre) by (subst gg; lia).
  pose proof (ref_blk_hdr g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr ltac:(rewrite HO0; exact HNT2)) as Hhdr.
  pose proof (ref_blk_tile g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hg1 Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr) as Htile.
  rewrite <- HNB, <- HBLK in Hhdr, Htile.
  assert (Hrows : rows_of nc_pre nb = n) by (unfold rows_of; rewrite Z.min_r; lia).
  rewrite Hrows in Hhdr, Htile.
  replace (gg * nc_pre + nb * 8) with (gg * nc_pre + (nc_pre - n)) in Hhdr, Htile by lia.
  assert (E0 : w0 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 0 (n - 1)) * kc_pre).
  { rewrite Z.min_l by lia. rewrite PreH8. ring. }
  assert (E1 : w1 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 1 (n - 1)) * kc_pre) by (rewrite PreH21, PreH8; unfold zmin; ring).
  assert (E2 : w2 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 2 (n - 1)) * kc_pre) by (rewrite PreH22, PreH8; unfold zmin; ring).
  assert (E3 : w3 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 3 (n - 1)) * kc_pre) by (rewrite PreH23, PreH8; unfold zmin; ring).
  assert (E4 : w4 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 4 (n - 1)) * kc_pre) by (rewrite PreH24, PreH8; unfold zmin; ring).
  assert (E5 : w5 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 5 (n - 1)) * kc_pre) by (rewrite PreH25, PreH8; unfold zmin; ring).
  assert (E6 : w6 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 6 (n - 1)) * kc_pre) by (rewrite PreH26, PreH8; unfold zmin; ring).
  assert (E7 : w7 - wb = (gg * nc_pre + (nc_pre - n) + Z.min 7 (n - 1)) * kc_pre) by (rewrite PreH27, PreH8; unfold zmin; ring).
  rewrite E0, E1, E2, E3, E4, E5, E6, E7.
  rewrite <- Htile.
  rewrite <- Hhdr.
  pose proof (blk_total g_pre nc_pre kc_pre extra_bytes_pre Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr) as Hbt.
  rewrite <- HNB, <- HBLK, <- HNT2 in Hbt.
  pose proof (PAY_ge 0 kc_pre 0 Hkc1) as Hpg.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv).
  { unfold zmin. apply Z.min_l. lia. }
  rewrite HDz.
  rewrite HPAY.
  replace (64 * ((kc_pre + 7) / 8)) with (pay kc_pre - 32) by (unfold pay, kbc; lia).
  rewrite PreH9.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; assumption. }
  assert (Hgap : forall p, (gg * NBv + nb) * BLKv + pay kc_pre <= p < Z.min ((gg * NBv + nb) * BLKv + BLKv) NTv ->
     Znth p (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 = Znth p O0 0).
  { intros p Hp.
    pose proof (ref_blk_gap g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0 Hnc1 Hkc1 PreH18 gg nb p Hggr Hnbr) as Hgp0.
    rewrite <- HNB, <- HBLK, <- HNT2 in Hgp0.
    apply Hgp0. replace ((gg * NBv + nb + 1) * BLKv) with ((gg * NBv + nb) * BLKv + BLKv) by ring. exact Hp. }
  assert (HBpay : pay kc_pre <= BLKv) by (rewrite HBLK; unfold blk; lia).
  assert (HNBp : 1 <= NBv) by (rewrite PreH13; apply Z.div_le_lower_bound; lia).
  assert (HD0 : 0 <= (gg * NBv + nb) * BLKv).
  { apply Z.mul_nonneg_nonneg; [ | lia ].
    apply Z.add_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | lia ]. }
  sep_apply (block_merge_vc ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 _ _ ((gg * NBv + nb) * BLKv) (pay kc_pre) BLKv NTv
     HD0 Hpg HBpay Hbt HRL ltac:(lia) eq_refl eq_refl Hgap).
  assert (HFin : (gg + 1) * NBv * BLKv = (gg * NBv + nb) * BLKv + BLKv).
  { rewrite HNBn. ring. }
  assert (H64 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  assert (Hret : retval = ob + (gg * NBv + nb) * BLKv + pay kc_pre).
  { rewrite PreH1, PreH9. unfold pay, kbc. lia. }
  assert (Eb : b = bb + 4 * (hb * (gg + 1) * nc_pre)) by (rewrite PreH10; ring).
  assert (Hwrap : unsigned_last_nbits (unsigned_last_nbits retval 64 + extra_bytes_pre) 64 = ob + ((gg * NBv + nb) * BLKv + BLKv)).
  { 
    rewrite (unsigned_last_nbits_eq retval 64) by (rewrite Hret; lia).
    rewrite (unsigned_last_nbits_eq (retval + extra_bytes_pre) 64) by (rewrite Hret; lia).
    rewrite Hret. rewrite PreH14 in *. unfold pay, kbc in *. lia. }
  assert (HBp : BLKv = pay kc_pre + extra_bytes_pre) by (rewrite HBLK; reflexivity).
  rewrite <- PreH13, <- HBp.
  unfold zmin.
  rewrite HFin.
  unfold gg in *.
  split_pure.
  all: try exact (derivable1_refl _).
  all: first [ assumption | lia | (rewrite Eb; ring) | idtac ].
  all: try (apply coq_prop_andp_right; [ exact (derivable1_refl _) | assumption ]).

"""

HAND['entail_wit_6'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 1) by (destruct PreH11 as [[? ?] | [? ?]]; [ congruence | assumption ]).
  pose proof (bwin_from bb Bl hb b g_pre g nc_pre n 8 Hhb PreH5 PreH6 PreH2 PreH3 ltac:(lia) ltac:(lia) HBl PreH10) as Hwin.
  sep_apply slot_to_undef.
  split_pure.
  all: first [ assumption | fin_sp ].
"""

HAND['entail_wit_7'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 0) by (destruct PreH11 as [[? ?] | [? ?]]; [ assumption | congruence ]).
  sep_apply slot_to_undef.
  fin_sp.
"""

HAND['entail_wit_18'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  assert (Hhb : hb = 1) by (destruct PreH11 as [[? ?] | [? ?]]; [ congruence | assumption ]).
  pose proof (bwin_from bb Bl hb b g_pre g nc_pre n n Hhb PreH5 PreH6 PreH2 PreH3 ltac:(lia) ltac:(lia) HBl PreH10) as Hwin.
  assert (Hnbr : 0 <= nb < nblk nc_pre).
  { unfold nblk. split.
    - subst nb. apply Z.div_pos; lia.
    - assert (nb + 1 <= (nc_pre + 7) / 8) by (apply Z.div_le_lower_bound; lia). lia. }
  assert (Hggr : 0 <= gg < g_pre) by (subst gg; lia).
  pose proof (blk_total g_pre nc_pre kc_pre extra_bytes_pre Hnc1 Hkc1 PreH18 gg nb Hggr Hnbr) as Hbt.
  rewrite <- HNB, <- HBLK, <- HNT2 in Hbt.
  pose proof (PAY_ge 0 kc_pre 0 Hkc1) as Hpg.
  assert (HNBp : 1 <= NBv) by (rewrite PreH13; apply Z.div_le_lower_bound; lia).
  assert (HD0 : 0 <= (gg * NBv + nb) * BLKv).
  { apply Z.mul_nonneg_nonneg; [ | lia ].
    apply Z.add_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | subst nb; apply Z.div_pos; lia ]. }
  sep_apply (slot_split out n (sublist ((gg * NBv + nb) * BLKv) ((gg * NBv + nb) * BLKv + 32) O0) ltac:(lia)).
  rewrite (sub_sub O0 ((gg * NBv + nb) * BLKv) (4 * n) 32 HD0 ltac:(lia) ltac:(lia)).
  split_pure.
  all: first [ assumption | fin_sp ].
"""

HAND['entail_wit_19'] = """
  unfold @NAME@. right. intros.
  kpre.
  assert (Hhb : hb = 0) by (destruct PreH11 as [[? ?] | [? ?]]; [ assumption | congruence ]).
  sep_apply slot_to_undef.
  fin_sp.
"""

HAND['entail_wit_8_1'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  assert (Hhb : hb = 1) by exact PreH20. subst hb.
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
  rewrite (Z.quot_div_nonneg (b - bb) 4 Hbb0 ltac:(lia)).
  rewrite Hwo.
  assert (Hwin : 0 <= gg * nc_pre).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hwl : gg * nc_pre + (nc_pre - n) + 8 <= Zlength Bl).
  { rewrite HBl. assert (Eg : (gg + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia). rewrite Z.mul_add_distr_r in Eg. lia. }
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
  split_pure.
  all: first [ assumption | (rewrite <- PreH12, <- PreH13; lia) | (right; split; [ reflexivity | lia ]) | idtac ].
  rewrite ?Z.add_0_r. fin_sp.
"""

HAND['entail_wit_20_1'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 1) by assumption. subst hb.
  subst out.
  assert (Hwo : (b - bb) / 4 = gg * nc_pre + (nc_pre - n)).
  { rewrite PreH9. replace (bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * (gg * nc_pre + (nc_pre - n))) by ring.
    rewrite Z.mul_comm. apply Z.div_mul. lia. }
  assert (Hbb0 : 0 <= b - bb).
  { rewrite PreH9. assert (0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  rewrite (Z.quot_div_nonneg (b - bb) 4 Hbb0 ltac:(lia)).
  rewrite Hwo.
  assert (Hwin : 0 <= gg * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hwl : gg * nc_pre + (nc_pre - n) + n <= Zlength Bl).
  { rewrite HBl. assert (Eg : (gg + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia). rewrite Z.mul_add_distr_r in Eg. lia. }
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
  assert (Eb : b + n * 4 = bb + 4 * (1 * (gg * nc_pre + (nc_pre - n) + n))) by (rewrite PreH9; ring).
  unfold hdr_out, hdr_done, hdr_keep.
  sep_apply (uc_merge_m (ob + (gg * NBv + nb) * BLKv + 0) (ob + (gg * NBv + nb) * BLKv + 0 + 4 * n * 1) (4 * n) (32 - 4 * n) 32
     (bytes_of_words (sublist (gg * nc_pre + (nc_pre - n)) (gg * nc_pre + (nc_pre - n) + n) Bl))
     (sublist ((gg * NBv + nb) * BLKv + 4 * n) ((gg * NBv + nb) * BLKv + 32) O0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  unfold gg in *.
  kfin NBv nc_pre BLKv kc_pre extra_bytes_pre.
  rewrite ?Z.add_0_r. fin_sp.
"""

HAND['entail_wit_20_2'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 0) by assumption. subst hb.
  subst out.
  rewrite hdr_val_zero by reflexivity.
  assert (Eb : b = bb + 4 * (0 * (gg * nc_pre + (nc_pre - n) + n))) by (rewrite PreH9; ring).
  unfold hdr_out, hdr_done.
  unfold gg in *.
  kfin NBv nc_pre BLKv kc_pre extra_bytes_pre.
  rewrite ?Z.add_0_r. fin_sp.
"""

HAND['entail_wit_8_2'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  assert (Hhb : hb = 0) by assumption. subst hb.
  subst out.
  rewrite hdr_val_zero by reflexivity.
  assert (Eb : b = bb + 4 * (0 * (gg * nc_pre + (nc_pre - n) + 8))) by (rewrite PreH9; ring).
  unfold hdr_out, hdr_done.
  unfold gg in *.
  kfin NBv nc_pre BLKv kc_pre extra_bytes_pre.
  rewrite ?Z.add_0_r. fin_sp.
"""

HAND['return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  pose proof PreH12 as Hbnd. unfold bnd_ok in Hbnd.
  destruct Hbnd as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  quot2div. unfold ofs3 in *.
  assert (Hgg : g = 1) by lia. subst g.
  kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; lia. }
  assert (Hz : (g_pre - 1 + 1) * NBv * BLKv = NTv + extra_bytes_pre).
  { rewrite PreH13, PreH14, HNT. ring. }
  unfold zmin. rewrite Hz. rewrite Z.min_r by lia.
  unfold pbuf. rewrite HO0.
  rewrite (sublist_self (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) NTv) by lia.
  rewrite (Zsublist_nil O0 NTv NTv) by lia. rewrite app_nil_r.
  unfold out_buf.
  rewrite HX, HBl.
  apply derivable1_refl.
"""

HAND['entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  pose proof PreH28 as Hbnd. unfold bnd_ok in Hbnd.
  destruct Hbnd as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  quot2div. unfold ofs3 in *.
  pose proof (Zlength_nonneg O0) as HZ0.
  rewrite Z.sub_diag. rewrite !Z.mul_0_l.
  unfold zmin. rewrite Z.min_l by lia.
  unfold pbuf. rewrite (Zsublist_nil (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) 0 0) by lia.
  rewrite (sublist_self O0 (Zlength O0)) by lia. simpl app.
  unfold out_buf. rewrite HX, HBl.
  split_pure.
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

HAND['entail_wit_21_2'] = """
  unfold @NAME@. right. intros.
  fixsz. bndf.
  quot2div. unfold ofs2, ofs3 in *.
  subst n.
  assert (Hq : (nc_pre - 0) / 8 = NBv).
  { clear - PreH5 PreH14. pose proof (Z.div_mod nc_pre 8 ltac:(lia)). pose proof (Z.div_mod (nc_pre + 7) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound nc_pre 8 ltac:(lia)). pose proof (Z.mod_pos_bound (nc_pre + 7) 8 ltac:(lia)).
    replace (nc_pre - 0) with nc_pre in * by lia. lia. }
  rewrite Hq in *.
  subst b out.
  assert (HBp : BLKv = 32 + 64 * ((kc_pre + 7) / 8) + extra_bytes_pre) by exact PreH15.
  rewrite <- PreH14, <- HBp.
  assert (Hr : (g_pre - g + 1) * NBv * BLKv = ((g_pre - g) * NBv + NBv) * BLKv) by ring.
  rewrite Hr.
  split_pure.
  all: try (first [ assumption | (rewrite Z.sub_0_r; ring) | ring | lia ]).
  all: try exact (derivable1_refl _).
"""

HAND['entail_wit_22'] = """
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

HAND['entail_wit_5'] = """
  unfold @NAME@. right. intros.
  clear PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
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

HAND['entail_wit_17'] = """
  unfold @NAME@. right. intros.
  kpre. kblk nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre. kblk2 nc_pre kc_pre extra_bytes_pre NBv BLKv NTv g_pre gg nb.
  subst out.
  assert (HDz : zmin ((gg * NBv + nb) * BLKv) NTv = (gg * NBv + nb) * BLKv).
  { unfold zmin. apply Z.min_l. lia. }
  rewrite HDz.
  assert (HRL : Zlength (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) = NTv).
  { rewrite HNT2. apply ref_len; assumption. }
  sep_apply (block_split ob (pack_refh g_pre nc_pre kc_pre extra_bytes_pre X hb Bl O0) O0 ((gg * NBv + nb) * BLKv) (pay kc_pre) NTv
     HD0 Hpg Hbt ltac:(lia) HO0).
  assert (HM1 : 0 <= gg * nc_pre * kc_pre) by (apply Z.mul_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg | ]; lia).
  assert (HM2 : 0 <= (nc_pre - n) * kc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HL1 : (gg * nc_pre + (nc_pre - n) + n) * kc_pre <= g_pre * nc_pre * kc_pre).
  { apply Z.mul_le_mono_nonneg_r; [ lia | ].
    assert (Eg : (gg + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia).
    rewrite Z.mul_add_distr_r in Eg. lia. }
  assert (HL2 : (gg * nc_pre + (nc_pre - n) + n) * kc_pre = gg * nc_pre * kc_pre + (nc_pre - n) * kc_pre + n * kc_pre) by ring.
  rewrite HL2 in HL1.
  assert (HPAY' : 64 * ((kc_pre + 7) / 8) = pay kc_pre - 32) by (unfold pay, kbc; lia).
  rewrite HPAY.
  rewrite HPAY'.
  assert (Hncase : n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia.
  rewrite ?Z.add_0_r.
  destruct Hncase as [E | [E | [E | [E | [E | [E | E]]]]]]; subst n;
    unfold zmin in *; minsplit;
    fin_sp.
"""
