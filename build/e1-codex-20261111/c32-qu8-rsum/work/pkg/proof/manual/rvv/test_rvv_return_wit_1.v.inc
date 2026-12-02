Proof. unfold test_rvv_return_wit_1;left;pre_process;rvv_sizes;subst retval_2.
pose proof (rvv_vsl_small @N@ vf batch ltac:(assumption) ltac:(lia)) as HV.
assert (Hvl:retval=batch) by lia;rewrite Hvl in *;clear Hvl.
prop_apply (uchar_bounds input_pre (batch_pre+15) A);Intros.
assert (HA:rs_bound 255 A) by assumption.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r in *.
assert (Hload:rv_vle_u8_list batch (sublist(input-input_pre)(batch_pre+15)A)=rs_win(batch_pre-batch)batch A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rewrite Hload.
set (V:=rs_win (batch_pre-batch) batch A) in *.
assert (HLV:Zlength V=batch) by (unfold V;apply rs_win_length;lia).
assert (HBV:rs_bound 255 V) by (unfold V;apply rs_bound_win;assumption).
rewrite (rvv_widen_prefix batch V T ltac:(lia) HLV HBV).
assert (HB16:rs_bound 65535 V) by (apply (rs_bound_weaken 255 65535 V);[lia|exact HBV]).
assert (HM:rs_mod(rv_vwredsumu_val batch (V++T_2)(Znth 0 C 0))=rs_mod(rs_pref A batch_pre)).
{ rewrite (rvv_reduce_prefix batch V T_2 (Znth 0 C 0) ltac:(lia) HLV HB16).
  transitivity (rs_mod(rs_pref A (batch_pre-batch)+rs_sum V)).
  - apply rs_mod_replace_left;assumption.
  - unfold V;rewrite <- rs_prefix_window by lia;replace (batch_pre-batch+batch) with batch_pre by ring;reflexivity. }
assert (HE:unsigned_last_nbits (Init+rv_vmv_x_s_u32 (rv_vwredsumu_val batch (V++T_2)(Znth 0 C 0)::T_3))32=rs_mod(Init+rs_pref A batch_pre)).
{ change (rs_mod(Init+rs_mod(rv_vwredsumu_val batch (V++T_2)(Znth 0 C 0)))=rs_mod(Init+rs_pref A batch_pre)).
  rewrite HM;apply rs_mod_add_r. }
rewrite HE;entailer!.
Qed.
