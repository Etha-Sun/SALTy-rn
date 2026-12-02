Proof.
 unfold test_rvv_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Hvl : retval_2 = n).
 { rewrite PreH5. apply vsl_app_small with (N:=32); auto; lia. }
 rewrite Hvl in *. clear Hvl retval_2.
 subst input_a input_b.
 replace (input_a_pre + k * 4 - input_a_pre) with (k*4) by lia.
 replace (input_b_pre + k * 4 - input_b_pre) with (k*4) by lia.
 rewrite !Z.quot_mul by lia.
 rewrite rvv_block_values by lia.
 replace (n-n) with 0 by lia. rewrite FloatArray.undef_full_empty.
 pose proof (join_output_prefix 0 output_pre k n X B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Ho.
 rewrite PreH18, PreH19 in Ho.
 replace (output_pre+k*4) with output in Ho by lia.
 replace (k+n) with (batch_pre ÷ 4) in Ho by lia.
 sep_apply Ho. entailer!.
Qed.
