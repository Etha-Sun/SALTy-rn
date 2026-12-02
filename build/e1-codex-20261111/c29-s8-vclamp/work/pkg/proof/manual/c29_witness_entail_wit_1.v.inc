Proof.
 unfold c29_witness_entail_wit_1. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite ?Z.add_0_r.
 sep_apply (CharArray.full_to_undef_full &( "input" ) 8 c29_zeros).
 sep_apply (CharArray.full_to_undef_full &( "a" ) 1 (c29_out (-1) 1 1 c29_zeros)).
 sep_apply (CharArray.full_to_undef_full &( "b" ) 1 (c29_out (-1) 1 1 c29_zeros)).
 entailer!.
Qed.
