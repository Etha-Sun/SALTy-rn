Proof.
  unfold test_rvv_entail_wit_1. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  replace (sublist 0 0 X) with (@nil fp32) by reflexivity.
  change (lrelu_values c []) with (@nil fp32).
  pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as Hqr.
  pose proof (Z.rem_bound_pos batch_pre 4 ltac:(lia) ltac:(lia)) as Hrem.
  entailer!.
  replace (batch_pre ÷ 4 - (batch_pre ÷ 4 - 0)) with 0 by lia.
  rewrite FloatArray.undef_full_empty. entailer!.
Qed.
