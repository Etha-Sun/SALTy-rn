Proof.
 unfold test_neon_return_wit_3;right;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 subst input output;rewrite ?Z.quot_1_r in *.
 assert (HB:batch=0 \/ batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) by lia.
 destruct HB as [HB|[HB|[HB|[HB|[HB|[HB|[HB|HB]]]]]]];rewrite HB in *;clear HB batch;c30_bits;try lia;
 c30_models.
 repeat c30_merge.
 c30_finish.
Qed.
