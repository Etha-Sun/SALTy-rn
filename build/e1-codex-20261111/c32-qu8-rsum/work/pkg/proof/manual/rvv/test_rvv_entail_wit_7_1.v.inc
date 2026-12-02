Proof. unfold test_rvv_entail_wit_7_1;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
assert (Hexit:iters=1) by lia;subst iters.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r in *;rvv_constants.
replace (num_full_vecs-1-1) with (num_full_vecs-2) in * by ring.
assert (Hload:rv_vle_u8_list @N@ (sublist (input-input_pre)(batch_pre+15)A)=rs_win(batch_pre-batch-@N@) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rewrite Hload.
pose proof (rvv_add_facts @N@ W (rs_win(batch_pre-batch-@2N@) @N@ A) (255*(num_full_vecs-2))
 ltac:(lia) ltac:(assumption) (rs_win_length A (batch_pre-batch-@2N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) ltac:(assumption) (rs_bound_win 255 A (batch_pre-batch-@2N@) @N@ HA)) as [HBa HSa].
set (U:=rv_vwaddu16_8_list @N@ W (rs_win(batch_pre-batch-@2N@) @N@ A)) in *.
assert (HLU:Zlength U=@N@) by (unfold U,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
replace (255*(num_full_vecs-2)+255) with (255*(num_full_vecs-1)) in HBa by ring.
pose proof (rvv_add_facts @N@ U (rs_win(batch_pre-batch-@N@) @N@ A) (255*(num_full_vecs-1))
 ltac:(lia) HLU (rs_win_length A (batch_pre-batch-@N@) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(nia) HBa (rs_bound_win 255 A (batch_pre-batch-@N@) @N@ HA)) as [HBb HSb].
set (R:=rv_vwaddu16_8_list @N@ U (rs_win(batch_pre-batch-@N@) @N@ A)) in *.
assert (HLR:Zlength R=@N@) by (unfold R,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HBR:rs_bound 65535 R) by (apply (rs_bound_weaken (255*(num_full_vecs-1)+255) 65535 R);[nia|assumption]).
pose proof (rs_prefix_window A (batch_pre-batch-@2N@) @N@ ltac:(lia) ltac:(lia)) as HP0.
pose proof (rs_prefix_window A (batch_pre-batch-@N@) @N@ ltac:(lia) ltac:(lia)) as HP1.
replace (batch_pre-batch-@2N@+@N@) with (batch_pre-batch-@N@) in HP0 by ring.
replace (batch_pre-batch-@N@+@N@) with (batch_pre-batch) in HP1 by ring.
set (S:=rv_vwredsumu_val @N@ R (Znth 0 C_3 0)).
assert (HM:rs_mod S=rs_mod(rs_pref A (batch_pre-batch))).
{ unfold S;rewrite rvv_reduce_sum by assumption;rewrite HSb,HSa.
  replace (Znth 0 C_3 0+(rs_sum W+rs_sum(rs_win(batch_pre-batch-@2N@) @N@ A)+rs_sum(rs_win(batch_pre-batch-@N@) @N@ A))) with ((Znth 0 C_3 0+rs_sum W)+(rs_sum(rs_win(batch_pre-batch-@2N@) @N@ A)+rs_sum(rs_win(batch_pre-batch-@N@) @N@ A))) by ring.
  transitivity (rs_mod(rs_pref A (batch_pre-batch-@2N@)+(rs_sum(rs_win(batch_pre-batch-@2N@) @N@ A)+rs_sum(rs_win(batch_pre-batch-@N@) @N@ A)))).
  - apply rs_mod_replace_left;assumption.
  - f_equal;lia. }
change (rv_vwredsumu_val @N@ R (Znth 0 C_3 0)) with S.
Exists (S::T_7). rewrite Zlength_cons,Znth0_cons.
clearbody S;clear dependent U.
entailer_with ltac:(assumption || reflexivity || lia).
Qed.
