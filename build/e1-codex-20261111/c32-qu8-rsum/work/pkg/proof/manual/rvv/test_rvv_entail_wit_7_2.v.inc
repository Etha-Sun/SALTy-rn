Proof. unfold test_rvv_entail_wit_7_2;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
pose proof (Z.quot_rem batch @N@ ltac:(lia)) as E.
pose proof (Z.rem_bound_pos batch @N@ ltac:(lia) ltac:(lia)) as Hr.
pose proof (Z.quot_pos batch @N@ ltac:(lia) ltac:(lia)) as Hq0.
assert (Hq:0<batch ÷ @N@<252) by nia.
rewrite (unsigned_last_nbits_eq (batch ÷ @N@-1)64) in * by (cbn;nia).
assert (Hq1:batch ÷ @N@=1) by lia;rewrite Hq1 in *.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r in *;rvv_constants.
assert (Hload:rv_vle_u8_list @N@ (sublist (input-input_pre)(batch_pre+15)A)=rs_win(batch_pre-batch) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rewrite Hload,rvv_zero16 by lia.
pose proof (rs_zero_facts (Z.to_nat @N@) 0 ltac:(lia)) as [HB0 HS0].
assert (HL0:Zlength(repeat 0 (Z.to_nat @N@))=@N@) by reflexivity.
pose proof (rvv_add_facts @N@ (repeat 0 (Z.to_nat @N@)) (rs_win(batch_pre-batch) @N@ A) 0
 ltac:(lia) HL0 (rs_win_length A (batch_pre-batch) @N@ ltac:(lia) ltac:(lia) ltac:(lia))
 ltac:(lia) HB0 (rs_bound_win 255 A (batch_pre-batch) @N@ HA)) as [HB HS].
set (R:=rv_vwaddu16_8_list @N@ (repeat 0 (Z.to_nat @N@)) (rs_win(batch_pre-batch) @N@ A)) in *.
assert (HLR:Zlength R=@N@) by (unfold R,rv_vwaddu16_8_list;apply Zlength_vmap2;lia).
assert (HBR:rs_bound 65535 R) by (apply (rs_bound_weaken 255 65535 R);[lia|exact HB]).
pose proof (rs_prefix_window A (batch_pre-batch) @N@ ltac:(lia) ltac:(lia)) as HP.
set (S:=rv_vwredsumu_val @N@ R (Znth 0 C_2 0)).
assert (HM:rs_mod S=rs_mod(rs_pref A (batch_pre-Z.rem batch @N@))).
{ unfold S;rewrite rvv_reduce_sum by assumption;rewrite HS,HS0,Z.add_0_l.
  transitivity (rs_mod(rs_pref A (batch_pre-batch)+rs_sum(rs_win(batch_pre-batch) @N@ A))).
  - apply rs_mod_replace_left;assumption.
  - rewrite <- HP;f_equal;f_equal;nia. }
change (rv_vwredsumu_val @N@ R (Znth 0 C_2 0)) with S.
Exists (S::T_5). rewrite Zlength_cons,Znth0_cons.
clearbody S;clear dependent R.
entailer_with ltac:(assumption || reflexivity || lia).
Qed.
