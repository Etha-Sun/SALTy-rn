Proof. unfold test_neon_return_wit_1;left;pre_process;subst retval.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
pose proof (rs_crem2048_le batch_pre ltac:(lia)) as Hremle.
pose proof (Z.rem_bound_pos batch_pre 2048 ltac:(lia) ltac:(lia)) as Hrem.
set (k:=(Z.rem batch_pre 2048-batch_2) ÷ 16) in *.
assert (Hk:0<=k<128) by (apply rs_quot16_range;lia).
pose proof (neon_tail_step A (batch_pre-batch_2) batch_2 W k
 ltac:(lia) ltac:(lia) HA ltac:(lia) ltac:(assumption) Hk ltac:(assumption)) as [HB HS].
set (V:=n_vmulq_u8 (n_vld1q_u8(win_get (batch_pre-batch_2)16 A)) (n_vld1q_u8(win_get(16-batch_2)16 rs_mask))) in *.
set (R:=n_vpadalq_u8 W V) in *.
assert (HLR:Zlength R=8) by (unfold R;apply neon_pair8_length).
assert (Hnew:rs_mod(rs_sum C_2+rs_sum R)=rs_mod(rs_pref A batch_pre)).
{ rewrite HS;replace (rs_sum C_2+(rs_sum W+rs_sum(rs_win (batch_pre-batch_2)batch_2 A))) with ((rs_sum C_2+rs_sum W)+rs_sum(rs_win (batch_pre-batch_2)batch_2 A)) by ring.
  transitivity (rs_mod(rs_pref A (batch_pre-batch_2)+rs_sum(rs_win (batch_pre-batch_2)batch_2 A))).
  - apply rs_mod_replace_left;assumption.
  - rewrite <- rs_prefix_window by lia;replace (batch_pre-batch_2+batch_2) with batch_pre by ring;reflexivity. }
entailer!.
assert (HE:unsigned_last_nbits(Init+n_vaddvq_u32(n_vpadalq_u16 C_2 R))32=rs_mod(Init+rs_pref A batch_pre)).
{ change (rs_mod(Init+n_vaddvq_u32(n_vpadalq_u16 C_2 R))=rs_mod(Init+rs_pref A batch_pre)).
rewrite neon_reduce_sum by apply neon_pair16_length.
rewrite neon_pair16_sum by assumption.
rewrite Hnew;apply rs_mod_add_r. }
rewrite HE;entailer!.
Qed.
