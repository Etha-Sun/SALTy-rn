Proof.
 unfold test_neon_entail_wit_1. right. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 entailer!. rewrite Z.sub_diag. apply div_related_zero.
Qed.
