Proof.
  unfold test_rvv_return_wit_1. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HXlen : Zlength X = n).
  { match goal with H : lrelu_ok _ _ _ |- _ => unfold lrelu_ok in H; destruct H as [Hlen _]; lia end. }
  replace ((input_pre + (n-vlmax)*4 - input_pre) ÷ 4) with (n-vlmax)
    by (replace (input_pre + (n-vlmax)*4 - input_pre) with ((n-vlmax)*4) by lia;
        rewrite Z.quot_mul by lia; reflexivity).
  rewrite rv_lrelu_block_slice by lia.
  rewrite lrelu_prefix by lia.
  sep_apply (merge_lrelu_blocks output_pre c X (n-vlmax) vlmax ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (n-vlmax+vlmax) with n by lia. subst n. cancel.
Qed.
