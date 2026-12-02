Proof. unfold c30_witness_entail_wit_2;right;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size];rewrite Z.add_0_r.
 fsep_apply(UCharArray.full_to_undef_full (&("input")) 1 c30_zeros).
 pose proof(UCharArray.undef_full_merge_to_undef_full (&("input")) 1 8 ltac:(lia)) as HH.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in HH.
 fsep_apply HH. c30_forget;entailer!.
Qed.
