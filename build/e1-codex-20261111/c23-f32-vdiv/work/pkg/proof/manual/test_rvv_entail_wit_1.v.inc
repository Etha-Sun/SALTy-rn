Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst retval.
 replace(Z.quot batch_pre 4-(Z.quot batch_pre 4-@M@)-@M@)with 0 by lia.
 rewrite !Z.sub_diag, !Z.quot_0_l by lia.
 Exists T_2 T. rewrite div_values_zero,FloatArray.full_empty.
 replace(Z.quot batch_pre 4-@M@+@M@)with(Z.quot batch_pre 4)by lia.
 entailer!;lia.
Qed.
