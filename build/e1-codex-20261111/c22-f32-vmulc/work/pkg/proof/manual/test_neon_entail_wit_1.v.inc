Proof.
 unfold test_neon_entail_wit_1. right. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 rewrite Z.sub_diag. unfold win_get. rewrite sublist_self by lia.
 entailer!. apply related_zero.
Qed.
