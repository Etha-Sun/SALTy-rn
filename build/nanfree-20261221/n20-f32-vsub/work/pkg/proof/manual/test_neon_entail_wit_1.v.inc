Proof.
 unfold test_neon_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 Exists (@nil fp32) 0. rewrite FloatArray.full_empty.
 entailer!.
 all: try lia.
 all: try apply sub_related_zero.
Qed.
