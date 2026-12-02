Lemma proof_of_test_rvv_return_wit_1 : test_rvv_return_wit_1.
Proof.
 unfold test_rvv_return_wit_1;right;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Ei:i=n) by lia;subst i.
 rewrite (store_min_active vl VA VB (sublist (n-vl) n X) (sublist (n-vl) n Y) T_3) by auto;try lia.
 assert (Hm: min_values (n-vl) X Y ++ min_values vl (sublist (n-vl) n X) (sublist (n-vl) n Y)=min_values n X Y).
 { pose proof (min_values_append (n-vl) vl n X Y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
 replace (n-vl+vl) with n in E by lia;exact E. }
 pose proof (FloatArray.full_merge_to_full output_pre (n-vl) n
 (min_values (n-vl) X Y) (min_values vl (sublist (n-vl) n X) (sublist (n-vl) n Y)) ltac:(lia)) as Hmerge.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
 replace (n-(n-vl)) with vl in Hmerge by lia.
 replace (output_pre+(n-vl)*4) with p_out in Hmerge by lia.
 sep_apply Hmerge.
 rewrite Hm. replace (batch_pre ÷ 4) with n by lia.
 entailer!.
Qed.
