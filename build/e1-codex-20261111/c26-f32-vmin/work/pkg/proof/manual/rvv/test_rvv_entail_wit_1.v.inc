Lemma proof_of_test_rvv_entail_wit_1 : test_rvv_entail_wit_1.
Proof.
 unfold test_rvv_entail_wit_1;left;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply (FloatArray.full_Zlength input_a_pre (Z.quot batch_pre 4) X). Intros.
 prop_apply (FloatArray.full_Zlength input_b_pre (Z.quot batch_pre 4) Y). Intros.
 rewrite ?Z.sub_diag,?Z.quot_0_l.
 replace (0+retval-retval) with 0 by lia.
 Exists (rv_vle_f32_list retval (sublist 0 (Z.quot batch_pre 4) Y)++T_2)
 (rv_vle_f32_list retval (sublist 0 (Z.quot batch_pre 4) X)++T).
 change (min_values 0 X Y) with (@nil fp32).
 rewrite FloatArray.full_empty.
 entailer!.
 all: try (rewrite Zlength_app,Zlength_vle_f32 by lia;lia).
 all: try (apply active_load;lia).
 all: try lia.
 all: replace (Z.quot batch_pre 4-(0+retval)+retval) with (Z.quot batch_pre 4) by lia;apply derivable1_refl.
Qed.
