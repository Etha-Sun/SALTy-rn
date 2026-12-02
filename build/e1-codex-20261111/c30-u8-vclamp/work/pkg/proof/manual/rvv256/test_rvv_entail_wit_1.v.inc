Proof.
 unfold test_rvv_entail_wit_1;right;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 rewrite ?Z.sub_diag in *. csimpl. entailer!.
 apply c30_load_active;lia.
Qed.
