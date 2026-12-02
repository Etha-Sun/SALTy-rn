Proof.
 unfold test_neon_partial_solve_wit_53;intro Hp;clear Hp;unfold test_neon_partial_solve_wit_53_aux;intros.
 assert(HB:batch=0 \/ batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) by lia.
 destruct HB as [HB|[HB|[HB|[HB|[HB|[HB|[HB|HB]]]]]]];rewrite HB in *;clear HB batch;c30_bits;try lia;
 try unfold UndefStructPreduint8x8_t, UndefStructPreduint16x4_t, UndefStructPreduint32x2_t;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 c30_list_abs;csimpl;try c30_overwrite;c30_align_undef;c30_forget;entailer!;lia.
Qed.
