Proof. unfold test_rvv_entail_wit_3;left;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r,?Z.add_0_r in *;rvv_constants.
assert (Hload0:rv_vle_u8_list @N@ (sublist (input_2-input_pre) (batch_pre+15) A)=rs_win (batch_pre-batch_2+(63-iters)*4*@N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload0.
pose proof (rvv_add_facts @N@ W0_2 (rs_win (batch_pre-batch_2+(62-iters)*4*@N@) @N@ A) (255*(62-iters))
 ltac:(lia) ltac:(assumption) (rs_win_length A (batch_pre-batch_2+(62-iters)*4*@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) ltac:(assumption) (rs_bound_win 255 A (batch_pre-batch_2+(62-iters)*4*@N@) @N@ HA)) as [HB0 HS0].
assert (HL0:Zlength (rv_vwaddu16_8_list @N@ W0_2 (rs_win (batch_pre-batch_2+(62-iters)*4*@N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (Hload1:rv_vle_u8_list @N@ (sublist ((input_2+@N@)-input_pre) (batch_pre+15) A)=rs_win ((batch_pre-batch_2+(63-iters)*4*@N@)+@N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload1.
pose proof (rvv_add_facts @N@ W1_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ A) (255*(62-iters))
 ltac:(lia) ltac:(assumption) (rs_win_length A ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ HA)) as [HB1 HS1].
assert (HL1:Zlength (rv_vwaddu16_8_list @N@ W1_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (Hload2:rv_vle_u8_list @N@ (sublist ((input_2+@2N@)-input_pre) (batch_pre+15) A)=rs_win ((batch_pre-batch_2+(63-iters)*4*@N@)+@2N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload2.
pose proof (rvv_add_facts @N@ W2_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ A) (255*(62-iters))
 ltac:(lia) ltac:(assumption) (rs_win_length A ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ HA)) as [HB2 HS2].
assert (HL2:Zlength (rv_vwaddu16_8_list @N@ W2_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (Hload3:rv_vle_u8_list @N@ (sublist ((input_2+@3N@)-input_pre) (batch_pre+15) A)=rs_win ((batch_pre-batch_2+(63-iters)*4*@N@)+@3N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rvv_constants;rewrite Hload3.
pose proof (rvv_add_facts @N@ W3_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ A) (255*(62-iters))
 ltac:(lia) ltac:(assumption) (rs_win_length A ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) ltac:(assumption) (rs_bound_win 255 A ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ HA)) as [HB3 HS3].
assert (HL3:Zlength (rv_vwaddu16_8_list @N@ W3_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ A))=@N@) by (unfold rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
pose proof (rs_prefix_four A (batch_pre-batch_2+(62-iters)*4*@N@) @N@ ltac:(lia) ltac:(lia)) as HP.
rvv_constants.
assert (Hsum:rs_sum (rv_vwaddu16_8_list @N@ W0_2 (rs_win (batch_pre-batch_2+(62-iters)*4*@N@) @N@ A))+rs_sum (rv_vwaddu16_8_list @N@ W1_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ A))+rs_sum (rv_vwaddu16_8_list @N@ W2_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ A))+rs_sum (rv_vwaddu16_8_list @N@ W3_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ A))+rs_pref A (batch_pre-batch_2)=rs_pref A (batch_pre-batch_2+(63-iters)*4*@N@)).
{ rvv_constants;rewrite HS0,HS1,HS2,HS3.
 replace (batch_pre-batch_2+(63-iters)*4*@N@) with ((batch_pre-batch_2+(62-iters)*4*@N@)+@4N@) by ring;lia. }
replace (62-(iters-1)) with (63-iters) by ring.
replace (255*(63-iters)) with (255*(62-iters)+255) by ring.
Exists (rv_vwaddu16_8_list @N@ W3_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@3N@) @N@ A)). Exists (rv_vwaddu16_8_list @N@ W2_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@2N@) @N@ A)). Exists (rv_vwaddu16_8_list @N@ W1_2 (rs_win ((batch_pre-batch_2+(62-iters)*4*@N@)+@N@) @N@ A)). Exists (rv_vwaddu16_8_list @N@ W0_2 (rs_win (batch_pre-batch_2+(62-iters)*4*@N@) @N@ A)). Exists C_3.
rewrite ?Z.add_0_r;rvv_constants;entailer!;try lia;try reflexivity.
Qed.
