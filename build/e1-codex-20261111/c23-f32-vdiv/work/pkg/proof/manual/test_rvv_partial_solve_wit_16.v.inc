Proof. unfold test_rvv_partial_solve_wit_16, test_rvv_partial_solve_wit_16_aux; try (left); pre_process;
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 try match goal with H: div_ok _ _ _ |- _ =>
   let HH := fresh "Hshape" in pose proof H as HH; destruct HH as [HX [HY Hnumeric]] end;
 try pose proof (Z.quot_rem batch_pre 4 ltac:(lia));
 try pose proof (Z.quot_rem batch 4 ltac:(lia));
 entailer!; rewrite ?Z.sub_diag in *; rewrite ?Z.rem_0_l, ?Z.quot_0_l in *;
 try lia; try (apply Z.quot_pos; lia);
 try (apply FloatArray.undef_full_split_to_undef_full; lia);
 try (unfold UndefStructPredfloat32x4_t; csimpl; entailer!);
 try (unfold UndefStructPredfloat32x2_t; csimpl; entailer!);
 try (unfold UndefStructPredvfloat32m4_t; csimpl; entailer!).
 Qed.
