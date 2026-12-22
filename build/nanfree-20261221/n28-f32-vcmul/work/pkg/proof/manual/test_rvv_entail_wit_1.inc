Proof.
 unfold test_rvv_entail_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof (Z.quot_rem batch_pre 4 ltac:(lia)) as HB.
 assert(Hn:0<Z.quot batch_pre 4)by lia.
 assert(Hq2:0<=Z.quot batch_pre 2)by(apply Z.quot_pos;lia).
 prop_apply(vcmul_full_index_valid input_a_pre (Z.quot batch_pre 2+3) X 0 (of32 0) ltac:(lia)). Intros_p Ha0.
 prop_apply(vcmul_full_index_valid input_a_pre (Z.quot batch_pre 2+3) X (Z.quot batch_pre 4) (of32 0) ltac:(pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));lia)). Intros_p Ha1.
 prop_apply(vcmul_full_index_valid input_b_pre (Z.quot batch_pre 2+3) Y 0 (of32 0) ltac:(lia)). Intros_p Hb0.
 prop_apply(vcmul_full_index_valid input_b_pre (Z.quot batch_pre 2+3) Y (Z.quot batch_pre 4) (of32 0) ltac:(pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));lia)). Intros_p Hb1.
 prop_apply(vcmul_undef_index_valid output_pre (Z.quot batch_pre 4) 0 ltac:(lia)). Intros_p Ho0.
 prop_apply(vcmul_undef_index_valid (output_pre+Z.quot batch_pre 4*4) (Z.quot batch_pre 4) 0 ltac:(lia)). Intros_p Ho1.
 rewrite !vcmul_uintptr_add by lia.

 assert(Hhalf:Z.quot batch_pre 2=2*Z.quot batch_pre 4).
 { pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));lia. }
 replace(Z.quot(input_a_pre+batch_pre-input_a_pre)4)with(Z.quot batch_pre 4)by(f_equal;lia).
 replace(Z.quot(input_b_pre+batch_pre-input_b_pre)4)with(Z.quot batch_pre 4)by(f_equal;lia).
 Exists T_4 T_3 T_2 T.
 rewrite !Z.sub_diag,?Z.quot_0_l,!cm_piece_zero,!FloatArray.full_empty.
 replace(output_pre+batch_pre)with(output_pre+Z.quot batch_pre 4*4)by lia.
 entailer!;try lia.
 all:try lia.
 rewrite Hhalf.
 replace(Z.quot batch_pre 4-retval+retval)with(Z.quot batch_pre 4)by lia.
 replace(Z.quot batch_pre 4+retval-retval)with(Z.quot batch_pre 4)by lia.
 rewrite ?Z.mul_0_l,?Z.add_0_r. entailer!.
Qed.
