Proof. unfold c30_witness_partial_solve_wit_1;intro Hpure;clear Hpure;unfold c30_witness_partial_solve_wit_1_aux;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite ?Z.add_0_r.
 c30_forget;entailer!;
 try reflexivity;try apply addr_of_LE_var_not_zero;try(apply c30_minvl_ok;lia);
 try (unfold c30_bytes,c30_zeros;repeat constructor;lia);try lia.
Qed.
