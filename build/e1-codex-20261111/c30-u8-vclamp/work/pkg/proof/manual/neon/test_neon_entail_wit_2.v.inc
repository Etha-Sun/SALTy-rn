Proof.
 unfold test_neon_entail_wit_2;right;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst input output;rewrite ?Z.quot_1_r in *.
 c30_models.
 repeat c30_merge.
 c30_finish.
Qed.
