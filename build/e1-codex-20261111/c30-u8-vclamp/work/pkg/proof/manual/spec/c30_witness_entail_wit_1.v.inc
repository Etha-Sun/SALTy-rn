Proof. unfold c30_witness_entail_wit_1;right;intros.
 change (sublist 0 1 (repeat_Z 0 8)) with c30_zeros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
 fsep_apply(UCharArray.full_to_undef_full (&("input")+1*1) (8-1) (sublist 1 8 (repeat_Z 0 8))).
 replace (8-1) with 7 by lia. c30_forget;entailer!.
Qed.
