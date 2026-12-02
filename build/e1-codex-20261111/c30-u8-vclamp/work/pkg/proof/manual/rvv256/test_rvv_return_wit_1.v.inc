Proof.
 unfold test_rvv_return_wit_1;right;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 csimpl. entailer!.
 assert (batch=0) by lia. subst batch.
 replace (k+vl+0-vl-0) with k by lia.
 replace (k+vl+0) with (k+vl) by lia.
 rewrite (c30_rvv_store vl k lo hi V L0 T_2 T_3) by assumption || lia.
 apply c30_prefix_append;lia.
Qed.
