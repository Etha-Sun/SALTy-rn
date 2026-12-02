Proof.
  unfold test_rvv_entail_wit_2. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  rewrite ?Z.sub_diag, ?Z.quot_0_l in *.
  assert (Hout : rnd_rvv_values (Z.quot batch_pre 4 - n) X ++
    rnd_rvv_block @N@ (sublist 0 n (sublist (Z.quot batch_pre 4-n) (Z.quot batch_pre 4) X))
      T T_2 T_3 T_4 T_5 T_6 =
    rnd_rvv_values (Z.quot batch_pre 4-(n-@N@)) X).
  { rewrite rvv_block_values by lia. rewrite rnd_values_prefix by lia.
    rewrite <- PreH16.
    replace (Zlength X-(n-@N@)) with ((Zlength X-n)+@N@) by lia.
    apply rnd_values_append; lia. }
  fold (rnd_rvv_block @N@ (sublist 0 n (sublist (Z.quot batch_pre 4-n) (Z.quot batch_pre 4) X))
    T T_2 T_3 T_4 T_5 T_6).
  rewrite Hout.
  replace (Z.quot batch_pre 4-n) with k_2 by lia.
  pose proof (advance_input_prefix input_pre k_2 (Z.quot batch_pre 4) vlmax X
    ltac:(lia) ltac:(lia) ltac:(lia) PreH16) as Ha.
  replace (Z.quot batch_pre 4-k_2) with n in Ha by lia.
  replace (input_pre+(k_2+vlmax)*4) with (input+vlmax*4) in Ha by lia.
  replace (input_pre+k_2*4) with input in Ha by lia.
  replace (Z.quot batch_pre 4-(k_2+vlmax)) with (n-vlmax) in Ha by lia.
  replace (k_2+vlmax) with (Z.quot batch_pre 4-(n-vlmax)) in Ha by lia.
  sep_apply Ha. entailer!.
  all: lia.
Qed.
