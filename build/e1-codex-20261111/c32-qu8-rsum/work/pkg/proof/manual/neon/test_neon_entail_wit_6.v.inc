Proof. unfold test_neon_entail_wit_6;left;pre_process.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
pose proof (rs_crem2048_le batch_pre ltac:(lia)) as Hremle.
pose proof (Z.rem_bound_pos batch_pre 2048 ltac:(lia) ltac:(lia)) as Hrem.
set (k:=(Z.rem batch_pre 2048-batch_2) ÷ 16) in *.
assert (Hk:0<=k<128) by (apply rs_quot16_range;lia).
pose proof (neon_load_step A (batch_pre-batch_2) W_2 k
 ltac:(lia) ltac:(lia) HA ltac:(assumption) Hk ltac:(assumption)) as [HB HS].
pose proof (rs_prefix_window A (batch_pre-batch_2) 16 ltac:(lia) ltac:(lia)) as HP.
assert (Hsum:rs_mod(rs_sum C_3+rs_sum(n_vpadalq_u8 W_2 (n_vld1q_u8(win_get (batch_pre-batch_2)16 A))))=rs_mod(rs_pref A (batch_pre-(batch_2-16)))).
{ rewrite HS;replace (rs_sum C_3+(rs_sum W_2+rs_sum(rs_win (batch_pre-batch_2)16 A))) with ((rs_sum C_3+rs_sum W_2)+rs_sum(rs_win (batch_pre-batch_2)16 A)) by ring.
  transitivity (rs_mod(rs_pref A (batch_pre-batch_2)+rs_sum(rs_win (batch_pre-batch_2)16 A))).
  - apply rs_mod_replace_left;assumption.
  - f_equal;replace (batch_pre-(batch_2-16)) with ((batch_pre-batch_2)+16) by ring;lia. }
assert (Hq:(Z.rem batch_pre 2048-(batch_2-16)) ÷ 16=k+1).
{ replace (Z.rem batch_pre 2048-(batch_2-16)) with ((Z.rem batch_pre 2048-batch_2)+16) by ring;unfold k;apply rs_quot16_step;lia. }
assert (Hr:Z.rem (Z.rem batch_pre 2048-(batch_2-16)) 16=0).
{ replace (Z.rem batch_pre 2048-(batch_2-16)) with ((Z.rem batch_pre 2048-batch_2)+16) by ring;rewrite rs_crem_add by lia;assumption. }
Exists (n_vpadalq_u8 W_2 (n_vld1q_u8(win_get (batch_pre-batch_2)16 A))). Exists C_3.
rewrite Hq,neon_pair8_length. entailer!;lia.
Qed.
