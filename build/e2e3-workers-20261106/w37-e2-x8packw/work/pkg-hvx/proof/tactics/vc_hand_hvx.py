"""Hand proofs of the verification conditions of the HVX units.  Keys: K_<name> for the K helper, safe_<name> for safe_load_u64, otherwise the VC name
without the kernel prefix.  Placeholder: @NAME@ = the full VC name."""
HAND = {}

HAND['K_entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  rewrite Z.sub_diag. rewrite Z.mul_0_r.
  unfold out_pfx.
  rewrite Zsublist_nil by lia.
  rewrite UCharArray.full_empty.
  rewrite Z.rem_0_l by lia.
  rewrite ?Z.add_0_r, ?Z.mul_0_l, Z.sub_0_r.
  prop_apply (uc_full_facts b n X). Intros.
  sep_apply uc_full_to_c.
  entailer!.
"""

HAND['K_entail_wit_5'] = """
  unfold @NAME@. right. intros.
  fixsz.
  assert (HA : 0 <= kc_pre - k) by lia.
  rewrite (Z.rem_mod_nonneg (kc_pre - k) 8 HA ltac:(lia)).
  match goal with H : (kc_pre - k) % 128 = 0 |- _ =>
    rewrite (Z.rem_mod_nonneg (kc_pre - k) 128 HA ltac:(lia)) in H; apply mod128_mod8 in H; rewrite H end.
  match goal with HX : bytes_ok X |- _ => sep_apply (c_full_to_uc_s8 b n X HX) end.
  entailer!.
"""

HAND['K_entail_wit_3'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D8.
  pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B8.
  assert (HR : 0 <= 64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 1024) by lia.
  replace (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) with (1024 + (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 1024)) by lia.
  sep_apply (c_slots128z (ob + 8 * (kc_pre - k)) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 1024) HR).
  replace (1024 + (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 1024) - 1024) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 1024) by lia.
  entailer!.
"""

HAND['K_entail_wit_4'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  match goal with HX : bytes_ok X |- _ =>
    rewrite (win_s8' X (w7_pre - b) (kc_pre - k_2) (w7_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w6_pre - b) (kc_pre - k_2) (w6_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w5_pre - b) (kc_pre - k_2) (w5_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w4_pre - b) (kc_pre - k_2) (w4_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w3_pre - b) (kc_pre - k_2) (w3_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w2_pre - b) (kc_pre - k_2) (w2_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w1_pre - b) (kc_pre - k_2) (w1_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia));
    rewrite (win_s8' X (w0_pre - b) (kc_pre - k_2) (w0_2 - b) HX ltac:(lia) ltac:(lia) ltac:(lia))
  end.
  assert (Hk0 : (kc_pre - k_2) mod 128 = 0) by (first [ assumption | (rewrite <- Z.rem_mod_nonneg by lia; assumption) ]).
  assert (Hk1 : (kc_pre - (k_2 - 128)) mod 128 = 0).
  { apply Z.mod_divide in Hk0; [ | lia ]. destruct Hk0 as [q Hq].
    replace (kc_pre - (k_2 - 128)) with ((q + 1) * 128) by lia. apply Z.mod_mul; lia. }
  assert (Hk2 : (kc_pre - (k_2 - 128)) % 128 = 0) by (rewrite Z.rem_mod_nonneg by lia; exact Hk1).
  Exists (k_2 - 128).
  entailer!.
  replace (8 * (kc_pre - (k_2 - 128))) with (8 * (kc_pre - k_2) + 1024) by lia.
  replace (ob + (8 * (kc_pre - k_2) + 1024) + 0 * 1) with (ob + 8 * (kc_pre - k_2) + 1024 * 1) by lia.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 1024)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 1024) by lia.
  replace (128 - 128) with 0 by lia.
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 0 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 128 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 256 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 384 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 512 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 640 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 768 * 1 + 128 * 1))).
  sep_apply (proj1 (CharArray.undef_full_empty (out_2 + 896 * 1 + 128 * 1))).
  match goal with HX : bytes_ok X |- _ =>
  match goal with |- context [CharArray.full (out_2 + 0 * 1) 128 (hvx_store_s8 ?a0)] =>
  match goal with |- context [CharArray.full (out_2 + 128 * 1) 128 (hvx_store_s8 ?a1)] =>
  match goal with |- context [CharArray.full (out_2 + 256 * 1) 128 (hvx_store_s8 ?a2)] =>
  match goal with |- context [CharArray.full (out_2 + 384 * 1) 128 (hvx_store_s8 ?a3)] =>
  match goal with |- context [CharArray.full (out_2 + 512 * 1) 128 (hvx_store_s8 ?a4)] =>
  match goal with |- context [CharArray.full (out_2 + 640 * 1) 128 (hvx_store_s8 ?a5)] =>
  match goal with |- context [CharArray.full (out_2 + 768 * 1) 128 (hvx_store_s8 ?a6)] =>
  match goal with |- context [CharArray.full (out_2 + 896 * 1) 128 (hvx_store_s8 ?a7)] =>
    sep_apply (k128_step X kc_pre (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b) (kc_pre - k_2)
      ob out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)))
      a0 a1 a2 a3 a4 a5 a6 a7 HX ltac:(lia) ltac:(apply mod128_mod8; exact Hk0) ltac:(lia)
      ltac:(intros oi Hin; simpl in Hin; destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; lia)
      eq_refl ltac:(lia) eq_refl ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity))
  end end end end end end end end end.
  entailer!.
"""

HAND['K_entail_wit_7'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  pose proof (Z.div_mod (kc_pre + 7) 8 ltac:(lia)) as D8.
  pose proof (Z.mod_pos_bound (kc_pre + 7) 8 ltac:(lia)) as B8.
  assert (HR : 0 <= 64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) by lia.
  replace (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k)) with (64 + (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64)) by lia.
  sep_apply (uc_slots8z (ob + 8 * (kc_pre - k)) (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) HR).
  replace (64 + (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) - 64) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k) - 64) by lia.
  entailer!.
"""

HAND['K_entail_wit_8'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  match goal with HX : bytes_ok X |- _ =>
    match goal with H : retval_8 = le_word X (w7_2 - b) 8 |- _ => rewrite (vstu8_le X (w7_2 - b) retval_8 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_7 = le_word X (w6_2 - b) 8 |- _ => rewrite (vstu8_le X (w6_2 - b) retval_7 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_6 = le_word X (w5_2 - b) 8 |- _ => rewrite (vstu8_le X (w5_2 - b) retval_6 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_5 = le_word X (w4_2 - b) 8 |- _ => rewrite (vstu8_le X (w4_2 - b) retval_5 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_4 = le_word X (w3_2 - b) 8 |- _ => rewrite (vstu8_le X (w3_2 - b) retval_4 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_3 = le_word X (w2_2 - b) 8 |- _ => rewrite (vstu8_le X (w2_2 - b) retval_3 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_2 = le_word X (w1_2 - b) 8 |- _ => rewrite (vstu8_le X (w1_2 - b) retval_2 HX ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval = le_word X (w0_2 - b) 8 |- _ => rewrite (vstu8_le X (w0_2 - b) retval HX ltac:(lia) ltac:(lia) H) end
  end.
  replace (w7_2 - b) with (w7_pre - b + (kc_pre - k_2)) by lia.
  replace (w6_2 - b) with (w6_pre - b + (kc_pre - k_2)) by lia.
  replace (w5_2 - b) with (w5_pre - b + (kc_pre - k_2)) by lia.
  replace (w4_2 - b) with (w4_pre - b + (kc_pre - k_2)) by lia.
  replace (w3_2 - b) with (w3_pre - b + (kc_pre - k_2)) by lia.
  replace (w2_2 - b) with (w2_pre - b + (kc_pre - k_2)) by lia.
  replace (w1_2 - b) with (w1_pre - b + (kc_pre - k_2)) by lia.
  replace (w0_2 - b) with (w0_pre - b + (kc_pre - k_2)) by lia.
  assert (Hk0 : (kc_pre - k_2) mod 8 = 0) by (first [ assumption | (rewrite <- Z.rem_mod_nonneg by lia; assumption) ]).
  assert (Hk1 : (kc_pre - (k_2 - 8)) mod 8 = 0).
  { apply Z.mod_divide in Hk0; [ | lia ]. destruct Hk0 as [q Hq].
    replace (kc_pre - (k_2 - 8)) with ((q + 1) * 8) by lia. apply Z.mod_mul; lia. }
  assert (Hk2 : (kc_pre - (k_2 - 8)) % 8 = 0) by (rewrite Z.rem_mod_nonneg by lia; exact Hk1).
  Exists (k_2 - 8).
  entailer!.
  replace (8 * (kc_pre - (k_2 - 8))) with (8 * (kc_pre - k_2) + 64) by lia.
  replace (ob + (8 * (kc_pre - k_2) + 64) + 0 * 1) with (ob + 8 * (kc_pre - k_2) + 64 * 1) by lia.
  replace (64 * ((kc_pre + 7) / 8) - (8 * (kc_pre - k_2) + 64)) with (64 * ((kc_pre + 7) / 8) - 8 * (kc_pre - k_2) - 64) by lia.
  replace (8 - 8) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 0 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 8 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 16 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 24 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 32 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 40 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 48 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out_2 + 56 * 1 + 8 * 1))).
  sep_apply (k8_step X kc_pre (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b) (kc_pre - k_2)
      ob out_2 (8 * (kc_pre - k_2)) (sublist 0 (8 * (kc_pre - k_2)) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)))
      ltac:(lia) Hk0 ltac:(lia)
      ltac:(intros oi Hin; simpl in Hin; destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; lia)
      eq_refl ltac:(lia) eq_refl).
  entailer!.
"""

HAND['K_entail_wit_9'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  assert (Hm : (kc_pre - k) mod 8 = 0) by (first [ assumption | (rewrite <- Z.rem_mod_nonneg by lia; assumption) ]).
  apply Z.mod_divide in Hm; [ | lia ]. destruct Hm as [q Hq].
  assert (Hd : (kc_pre + 7) / 8 = q + 1) by (symmetry; apply Z.div_unique with (r := k - 1); lia).
  rewrite Hd.
  replace (64 * (q + 1) - 8 * (kc_pre - k) - 64) with 0 by lia.
  replace (64 * (q + 1) - 8 * (kc_pre - k)) with (64 + 0) by lia.
  sep_apply (uc_slots8z (ob + 8 * (kc_pre - k)) 0 ltac:(lia)).
  entailer!.
"""

HAND['K_return_wit_2'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  subst k_2.
  assert (Hm : (kc_pre - 0) mod 8 = 0) by (first [ assumption | (rewrite <- Z.rem_mod_nonneg by lia; assumption) ]).
  apply Z.mod_divide in Hm; [ | lia ]. destruct Hm as [q Hq].
  assert (Hd : (kc_pre + 7) / 8 = q) by (symmetry; apply Z.div_unique with (r := 7); lia).
  assert (HZ : 8 * (kc_pre - 0) = Zlength (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b))).
  { rewrite Zlength_pack_k8 by lia. unfold kbc. rewrite Hd. lia. }
  rewrite (sublist_self _ _ HZ).
  rewrite Hd.
  replace (64 * q - 8 * (kc_pre - 0)) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (ob + 8 * (kc_pre - 0) + 0 * 1))).
  replace (64 * q) with (8 * (kc_pre - 0)) by lia.
  entailer!.
"""

HAND['K_return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz. quot2div.
  assert (Hm : (kc_pre - k) mod 8 = 0) by (first [ assumption | (rewrite <- Z.rem_mod_nonneg by lia; assumption) ]).
  apply Z.mod_divide in Hm; [ | lia ]. destruct Hm as [q Hq].
  assert (Hd : (kc_pre + 7) / 8 = q + 1) by (symmetry; apply Z.div_unique with (r := k - 1); lia).
  match goal with HX : bytes_ok X |- _ =>
    match goal with H : retval_8 = le_word X (w7 - b) k |- _ => rewrite (vstu8_le_k X (w7 - b) retval_8 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_7 = le_word X (w6 - b) k |- _ => rewrite (vstu8_le_k X (w6 - b) retval_7 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_6 = le_word X (w5 - b) k |- _ => rewrite (vstu8_le_k X (w5 - b) retval_6 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_5 = le_word X (w4 - b) k |- _ => rewrite (vstu8_le_k X (w4 - b) retval_5 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_4 = le_word X (w3 - b) k |- _ => rewrite (vstu8_le_k X (w3 - b) retval_4 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_3 = le_word X (w2 - b) k |- _ => rewrite (vstu8_le_k X (w2 - b) retval_3 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval_2 = le_word X (w1 - b) k |- _ => rewrite (vstu8_le_k X (w1 - b) retval_2 k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end;
    match goal with H : retval = le_word X (w0 - b) k |- _ => rewrite (vstu8_le_k X (w0 - b) retval k HX ltac:(lia) ltac:(lia) ltac:(lia) H) end
  end.
  replace (w7 - b) with (w7_pre - b + 8 * q) by lia.
  replace (w6 - b) with (w6_pre - b + 8 * q) by lia.
  replace (w5 - b) with (w5_pre - b + 8 * q) by lia.
  replace (w4 - b) with (w4_pre - b + 8 * q) by lia.
  replace (w3 - b) with (w3_pre - b + 8 * q) by lia.
  replace (w2 - b) with (w2_pre - b + 8 * q) by lia.
  replace (w1 - b) with (w1_pre - b + 8 * q) by lia.
  replace (w0 - b) with (w0_pre - b + 8 * q) by lia.
  rewrite Hd.
  replace (8 * (kc_pre - k)) with (64 * q) by lia.
  replace (64 * (q + 1) - 64 * q - 64) with 0 by lia.
  replace (8 - 8) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (ob + 64 * q + 64 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 0 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 8 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 16 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 24 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 32 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 40 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 48 * 1 + 8 * 1))).
  sep_apply (proj1 (UCharArray.undef_full_empty (out + 56 * 1 + 8 * 1))).
  replace (64 * (q + 1)) with (64 * q + 64) by lia.
  unfold out_pfx, kout.
  sep_apply (krem_step X kc_pre q k (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)
      ob out (64 * q) (sublist 0 (64 * q) (pack_k8 kc_pre X (w0_pre - b) (w1_pre - b) (w2_pre - b) (w3_pre - b) (w4_pre - b) (w5_pre - b) (w6_pre - b) (w7_pre - b)))
      ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(intros oi Hin; simpl in Hin; destruct Hin as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]; lia)
      eq_refl ltac:(lia) eq_refl).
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
  rewrite (le_word_sub T ii n_pre n_pre ltac:(lia) ltac:(lia) ltac:(lia)) in PreH10.
  rewrite PreH6.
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
  { rewrite PreH10. apply lor_step; [ lia | lia | apply bytes_znth; exact HF ]. }
  split_pure.
  all: first [ (fin3 ltac:(first [ exact Hl | idtac ])) | idtac ].
  all: try exact (derivable1_refl _).
  all: try assumption.
  all: try lia.
  entailer!.
"""


from vc_hand_hvx_kern import HK  # noqa: E402
for _k, _v in HK.items():
    HAND.setdefault(_k, _v)

HAND['CB_entail_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  unfold bwin_ok in PreH4.
  destruct PreH4 as (H1 & H2 & H3).
  rewrite (Z.quot_div_nonneg (b_pre - bb) 4 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod (b_pre - bb) 4 ltac:(lia)) as Hdm.
  set (s := (b_pre - bb) / 4) in *.
  assert (Hb : b_pre = bb + 4 * s) by lia.
  clearbody s. subst b_pre.
  subst nn.
  sep_apply (bias_split3 bb W s nwords_pre ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (bb + 4 * s - bb) with (4 * s) by lia.
  replace (4 * 0) with 0 by lia. replace (ob + 0 * 4 * 1) with ob by lia.
  replace (4 * nwords_pre - 0) with (4 * nwords_pre) by lia.
  replace (bb + 4 * s + 0 * 4) with (bb + 4 * s) by lia.
  assert (E0 : bytes_of_words (sublist s (s + 0) W) = nil) by (rewrite (Zsublist_nil W s (s + 0)) by lia; reflexivity).
  entailer!.
"""

HAND['CB_entail_wit_3'] = """
  unfold @NAME@. right. intros.
  fixsz.
  unfold bwin_ok in PreH7.
  destruct PreH7 as (H1 & H2 & H3).
  rewrite (Z.quot_div_nonneg (b_pre - bb) 4 ltac:(lia) ltac:(lia)).
  set (s := (b_pre - bb) / 4) in *.
  assert (Hs0 : 0 <= s) by (subst s; apply Z.div_pos; lia).
  rewrite Znth_sublist by lia.
  replace (nb + s) with (s + nb) by lia.
  rewrite (bow_snoc_sub W s nb Hs0 ltac:(lia) ltac:(lia)).
  assert (Hm : UCharArray.full ob (4 * nb) (bytes_of_words (sublist s (s + nb) W)) ** UCharArray.full (ob + nb * 4 * 1) 4 (le_bytes_u (Znth (s + nb) W 0) 4)
     |-- UCharArray.full ob (4 * nb + 4) (bytes_of_words (sublist s (s + nb) W) ++ le_bytes_u (Znth (s + nb) W 0) 4)).
  { apply (uc_merge ob (ob + nb * 4 * 1) (4 * nb) 4 _ _ ltac:(lia) ltac:(lia) ltac:(lia)). }
  sep_apply Hm.
  replace (4 * nb + 4) with (4 * (nb + 1)) by lia.
  replace (ob + nb * 4 * 1 + 4 * 1) with (ob + (nb + 1) * 4 * 1) by lia.
  replace (4 * nwords_pre - 4 * nb - 4) with (4 * nwords_pre - 4 * (nb + 1)) by lia.
  entailer!.
"""

HAND['CB_return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  try subst nn.
  unfold bwin_ok in PreH7.
  destruct PreH7 as (H1 & H2 & H3).
  rewrite (Z.quot_div_nonneg (b_pre - bb) 4 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod (b_pre - bb) 4 ltac:(lia)) as Hdm.
  set (s := (b_pre - bb) / 4) in *.
  assert (Hb : b_pre = bb + 4 * s) by lia.
  clearbody s. subst b_pre.
  assert (Hnb : nb = nwords_pre) by lia. subst nb.
  replace (4 * nwords_pre - 4 * nwords_pre) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (ob + nwords_pre * 4 * 1))).
  pose proof (bias_merge3 bb W s nwords_pre ltac:(lia) ltac:(lia) ltac:(lia)) as Hm.
  replace (bb + 4 * s + 0 * 4) with (bb + 4 * s) in Hm by lia.
  replace (bb + 4 * s - bb) with (4 * s) by lia.
  sep_apply Hm.
  entailer!.
"""

HAND['ZB_return_wit_1'] = """
  unfold @NAME@. right. intros.
  fixsz.
  rewrite vstu32_zero.
  replace (32 - 32) with 0 by lia.
  sep_apply (proj1 (UCharArray.undef_full_empty (out_pre + 32 * 1))).
  subst out_pre.
  entailer!.
"""

HAND['ZB_partial_solve_wit_2'] = """
  unfold @NAME@. intros Hpure. unfold @NAME@_aux. intros.
  fixsz.
  subst out_pre.
  entailer!.
"""
