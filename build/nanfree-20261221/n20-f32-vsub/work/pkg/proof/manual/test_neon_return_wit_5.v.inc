Proof.
 unfold test_neon_return_wit_5. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst batch. change (Z.quot 0 4) with 0 in *.
 assert (Hk : k=Z.quot batch_pre 4) by lia. subst k.
 rewrite Z.sub_0_r in *. rewrite FloatArray.undef_full_empty. Exists L_2. entailer!.
 all: try assumption.
Qed.
