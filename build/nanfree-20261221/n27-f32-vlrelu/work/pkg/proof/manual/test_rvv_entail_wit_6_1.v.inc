Proof.
  unfold test_rvv_entail_wit_6_1. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HXlen : Zlength X = n).
  { lia. }
  replace ((input_pre + i*4 - input_pre) ÷ 4) with i
    by (replace (input_pre + i*4 - input_pre) with (i*4) by lia;
        rewrite Z.quot_mul by lia; reflexivity).
  rewrite rv_lrelu_block_slice by lia.
  rewrite lrelu_split by lia. entailer!.
Qed.
