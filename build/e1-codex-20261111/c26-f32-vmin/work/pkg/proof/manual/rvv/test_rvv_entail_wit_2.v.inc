Lemma proof_of_test_rvv_entail_wit_2 : test_rvv_entail_wit_2.
Proof.
 unfold test_rvv_entail_wit_2;right;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Epa:(p_a-input_a_pre)÷4=i).
 { rewrite PreH20. replace (input_a_pre+i*4-input_a_pre) with (i*4) by ring. rewrite Z.quot_mul by lia;reflexivity. }
 assert (Epb:(p_b-input_b_pre)÷4=i).
 { rewrite PreH21. replace (input_b_pre+i*4-input_b_pre) with (i*4) by ring. rewrite Z.quot_mul by lia;reflexivity. }
 rewrite Epa,Epb.
 replace (i+retval_2-retval_2) with i by lia.
 rewrite <-PreH13.
 rewrite (store_min_active vl VA_2 VB_2 (sublist (i-vl) i X) (sublist (i-vl) i Y) T_5) by auto;try lia.
 assert (Hm:min_values (i-vl) X Y ++ min_values vl (sublist (i-vl) i X) (sublist (i-vl) i Y)=min_values i X Y).
 { pose proof (min_values_append (i-vl) vl i X Y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
 replace (i-vl+vl) with i in E by lia;exact E. }
 rewrite Hm.
 entailer!.
 all: try (rewrite Zlength_app,Zlength_vle_f32 by lia;lia).
 all: try (apply active_load;lia).
 all: lia.
Qed.
