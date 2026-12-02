Proof. unfold test_rvv_entail_wit_6;left;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r in *.
assert (Hload:rv_vle_u8_list @N@ (sublist (input_2-input_pre) (batch_pre+15) A)=rs_win (batch_pre-batch_2-iters*@N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rewrite Hload.
pose proof (rvv_add_facts @N@ W_2 (rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A)
 (255*(num_full_vecs-iters-1)) ltac:(lia) ltac:(assumption)
 (rs_win_length A (batch_pre-batch_2-(iters+1)*@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(nia)
 ltac:(assumption) (rs_bound_win 255 A (batch_pre-batch_2-(iters+1)*@N@) @N@ HA)) as [HB HS].
pose proof (rs_prefix_window A (batch_pre-batch_2-(iters+1)*@N@) @N@ ltac:(lia) ltac:(lia)) as HP.
assert (HM:rs_mod(Znth 0 C_3 0+rs_sum(rv_vwaddu16_8_list @N@ W_2 (rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A)))=rs_mod(rs_pref A (batch_pre-batch_2-iters*@N@))).
{ rewrite HS;replace (Znth 0 C_3 0+(rs_sum W_2+rs_sum(rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A))) with ((Znth 0 C_3 0+rs_sum W_2)+rs_sum(rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A)) by ring.
  transitivity (rs_mod(rs_pref A (batch_pre-batch_2-(iters+1)*@N@)+rs_sum(rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A))).
  - apply rs_mod_replace_left;assumption.
  - rewrite <- HP;f_equal;f_equal;ring. }
assert (HL:Zlength(rv_vwaddu16_8_list @N@ W_2 (rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A))=@N@).
{ unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia. }
replace (255*(num_full_vecs-(iters-1)-1)) with (255*(num_full_vecs-iters-1)+255) by ring.
replace (iters-1+1) with iters by ring.
Exists (rv_vwaddu16_8_list @N@ W_2 (rs_win (batch_pre-batch_2-(iters+1)*@N@) @N@ A)). Exists C_3.
rvv_constants;entailer!;try lia;try reflexivity.
Qed.
