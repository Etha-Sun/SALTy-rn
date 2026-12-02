Proof.
  unfold test_rvv_entail_wit_3. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HXlen : Zlength X = n).
  { match goal with H : lrelu_ok _ _ _ |- _ => unfold lrelu_ok in H; destruct H as [Hlen _]; lia end. }
  replace ((input_pre + (i+vlmax)*4 - input_pre) ÷ 4) with (i+vlmax)
    by (replace (input_pre + (i+vlmax)*4 - input_pre) with ((i+vlmax)*4) by lia;
        rewrite Z.quot_mul by lia; reflexivity).
  replace ((input_pre + i*4 - input_pre) ÷ 4) with i
    by (replace (input_pre + i*4 - input_pre) with (i*4) by lia;
        rewrite Z.quot_mul by lia; reflexivity).
  rewrite !rv_lrelu_block_slice by lia.
  sep_apply (merge_lrelu_blocks output_pre c X i vlmax ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (merge_lrelu_blocks output_pre c X (i+vlmax) vlmax ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (i+vlmax+vlmax) with (i+2*vlmax) by lia.
  entailer!.
Qed.
