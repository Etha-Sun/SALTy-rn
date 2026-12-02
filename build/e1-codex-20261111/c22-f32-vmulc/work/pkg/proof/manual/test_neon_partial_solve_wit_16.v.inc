Proof.
 unfold test_neon_partial_solve_wit_16. intro Hpure. unfold test_neon_partial_solve_wit_16_aux. pre_process.
 try unfold UndefStructPredfloat32x4_t; try unfold UndefStructPredfloat32x2_t.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite local_field_address.
 pose proof (Z.quot_rem batch 4 ltac:(lia)) as Qb.
 pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as Qp.
 entailer!.
 all: try lia.
 all: pose proof (aligned_tail_cases batch ltac:(lia) ltac:(lia)) as Hb;
     destruct Hb as [Hb | [Hb | [Hb | Hb]]]; subst batch;
     cbn [Z.land Z.quot Z.rem] in *; try lia; try contradiction.
Qed.
