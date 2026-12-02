Proof.
  unfold test_rvv_return_wit_1. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hvl : retval_2 = n).
  { rewrite PreH4. apply (vsl_app_small 32 vf n); auto; lia. }
  rewrite Hvl in *. clear Hvl retval_2.
  rewrite Z.sub_diag, FloatArray.undef_full_empty.
  rewrite rvv_block_values by lia.
  assert (E : Z.quot (a_ptr-input_a_pre) 4 = k).
  { replace (a_ptr-input_a_pre) with (k*4) by lia. rewrite Z.quot_mul by lia. reflexivity. }
  rewrite E. rewrite <- PreH18.
  pose proof (join_output_prefix output_pre k n X c ltac:(lia) ltac:(lia) ltac:(lia)) as Ho.
  replace (output_pre+k*4) with o_ptr in Ho by lia.
  replace (k+n) with (Zlength X) in Ho by lia.
  sep_apply Ho. entailer!.
Qed.
