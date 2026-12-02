Proof. unfold test_rvv_entail_wit_2;left;pre_process;rvv_sizes;subst;rvv_empty_tails.
prop_apply (UCharArray.full_Zlength input_pre (batch_pre+15) A);Intros.
assert (HLA:Zlength A=batch_pre+15) by assumption.
rewrite ?Z.mul_1_r, ?Z.add_0_r in *.
repeat rewrite rvv_load_window by lia.
rvv_constants.
replace (input_pre+(batch_pre-batch)-input_pre) with (batch_pre-batch) by ring.
replace (input_pre+(batch_pre-batch)+@N@-input_pre) with (batch_pre-batch+@N@) by ring.
replace (input_pre+(batch_pre-batch)+@2N@-input_pre) with (batch_pre-batch+@2N@) by ring.
replace (input_pre+(batch_pre-batch)+@3N@-input_pre) with (batch_pre-batch+@3N@) by ring.
rewrite rvv_zero16 by lia.
pose proof (rs_zero_facts (Z.to_nat @N@) 0 ltac:(lia)) as [HB HS].
assert (HLZ:Zlength(repeat 0 (Z.to_nat @N@))=@N@) by reflexivity.
Exists (repeat 0 (Z.to_nat @N@)). Exists (repeat 0 (Z.to_nat @N@)).
Exists (repeat 0 (Z.to_nat @N@)). Exists (repeat 0 (Z.to_nat @N@)). Exists C.
replace ((252-4) ÷ 4) with 62 by reflexivity.
cbn [Zlength]. rewrite ?Z.add_0_r. entailer!;try lia;try reflexivity.
Qed.
