Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 Exists T.
 replace(0+retval-retval)with 0 by lia.
 replace(input_pre+0*4-input_pre)with 0 by lia.
 rewrite Z.quot_0_l by lia. rewrite sqrt_values_zero,FloatArray.full_empty.
 replace(Z.quot batch_pre 4-(0+retval)+retval)with(Z.quot batch_pre 4)by lia.
 replace(output_pre+0*4)with output_pre by lia. entailer!;lia.
Qed.
