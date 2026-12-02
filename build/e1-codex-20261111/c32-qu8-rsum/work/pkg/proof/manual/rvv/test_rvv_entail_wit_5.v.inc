Proof. unfold test_rvv_entail_wit_5;left;pre_process;rvv_sizes;
try subst retval;try subst retval_2;rvv_empty_tails.
pose proof (Z.quot_rem batch @N@ ltac:(lia)) as E.
pose proof (Z.rem_bound_pos batch @N@ ltac:(lia) ltac:(lia)) as Hr.
pose proof (Z.quot_pos batch @N@ ltac:(lia) ltac:(lia)) as Hq0.
assert (Hq:0<batch ÷ @N@<252) by nia.
rewrite (unsigned_last_nbits_eq (batch ÷ @N@-1)64) in * by (cbn;nia).
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r in *.
assert (Hload:rv_vle_u8_list @N@ (sublist (input-input_pre) (batch_pre+15) A)=rs_win (batch_pre-batch) @N@ A).
{ rewrite rvv_load_window by lia;f_equal;lia. }
rewrite Hload,rvv_zero16 by lia.
pose proof (rs_zero_facts (Z.to_nat @N@) 0 ltac:(lia)) as [HB HS].
assert (HLZ:Zlength(repeat 0 (Z.to_nat @N@))=@N@) by reflexivity.
Exists (repeat 0 (Z.to_nat @N@)). Exists C.
replace (batch_pre-Z.rem batch @N@-((batch ÷ @N@-1)+1)*@N@) with (batch_pre-batch) by nia.
replace (255*(batch ÷ @N@-(batch ÷ @N@-1)-1)) with 0 by ring.
rewrite HS,?Z.add_0_r;rvv_constants;entailer!;try lia;try nia;try reflexivity.
Qed.
