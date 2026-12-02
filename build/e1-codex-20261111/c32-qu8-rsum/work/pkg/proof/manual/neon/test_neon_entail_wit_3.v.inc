Proof. unfold test_neon_entail_wit_3;left;pre_process.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
assert (Hc:16<=current_batch) by (apply rs_crem16_positive;lia).
set (k:=(2048-current_batch) ÷ 16) in *.
assert (Hk:0<=k<128) by (apply rs_quot16_range;lia).
pose proof (neon_load_step A (batch_pre-batch_2+2048-current_batch) W_2 k
 ltac:(lia) ltac:(lia) HA ltac:(assumption) Hk ltac:(assumption)) as [HB HS].
pose proof (rs_prefix_window A (batch_pre-batch_2+2048-current_batch) 16 ltac:(lia) ltac:(lia)) as HP.
assert (Hsum:rs_sum(n_vpadalq_u8 W_2 (n_vld1q_u8(win_get (batch_pre-batch_2+2048-current_batch) 16 A)))+rs_pref A (batch_pre-batch_2)=rs_pref A (batch_pre-batch_2+2048-(current_batch-16))).
{ replace (batch_pre-batch_2+2048-(current_batch-16)) with ((batch_pre-batch_2+2048-current_batch)+16) by ring;lia. }
assert (Hq:(2048-(current_batch-16)) ÷ 16=k+1).
{ replace (2048-(current_batch-16)) with ((2048-current_batch)+16) by ring;unfold k;apply rs_quot16_step;lia. }
assert (Hr:Z.rem(current_batch-16)16=0).
{ pose proof (rs_crem_add (current_batch-16) 16 ltac:(lia) ltac:(lia));replace (current_batch-16+16) with current_batch in * by ring;lia. }
rewrite (unsigned_last_nbits_eq (current_batch-16) 64) by (cbn;lia).
Exists (n_vpadalq_u8 W_2 (n_vld1q_u8(win_get (batch_pre-batch_2+2048-current_batch) 16 A))). Exists C_3.
rewrite Hq,neon_pair8_length. entailer!;lia.
Qed.
