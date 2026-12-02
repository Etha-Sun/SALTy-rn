Proof.
  unfold test_rvv_return_wit_1. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hvl : retval_2 = n).
  { rewrite PreH8. exact (vsl_app_small @N@ vf n PreH9 ltac:(lia)). }
  rewrite Hvl in *. clear Hvl retval_2.
  rewrite ?Z.sub_diag, ?Z.quot_0_l in *.
  rewrite FloatArray.undef_full_empty.
  fold (rnd_rvv_block n (sublist 0 n (sublist (Z.quot batch_pre 4-n) (Z.quot batch_pre 4) X))
    T T_2 T_3 T_4 T_5 T_6).
  rewrite rvv_block_values by lia. rewrite rnd_values_prefix by lia.
  replace (Z.quot batch_pre 4-n) with k by lia.
  pose proof (join_input_prefix input_pre k (Z.quot batch_pre 4) X ltac:(lia) PreH22) as Hi.
  replace (Z.quot batch_pre 4-k) with n in Hi by lia.
  replace (input_pre+k*4) with input in Hi by lia.
  sep_apply Hi.
  pose proof (join_output_prefix output_pre k n X ltac:(lia) ltac:(lia) ltac:(lia)) as Ho.
  rewrite PreH22 in Ho.
  replace (output_pre+k*4) with output in Ho by lia.
  replace (k+n) with (Z.quot batch_pre 4) in Ho by lia.
  sep_apply Ho. entailer!.
  all: lia.
Qed.
