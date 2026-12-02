Proof.
 unfold test_neon_partial_solve_wit_31;intro Hp;clear Hp;unfold test_neon_partial_solve_wit_31_aux;intros.
 unfold UndefStructPreduint8x8_t.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 fsep_apply(UCharArray.full_to_mixed_full input_pre batch_pre L0).
 fsep_apply(UCharArray.undef_full_to_mixed_full (input_pre+batch_pre*1) 7).
 pose proof(UCharArray.mixed_full_merge_to_mixed_full input_pre batch_pre (batch_pre+7) (map (@Some Z) L0) (repeat (@None Z) (Z.to_nat 7)) ltac:(lia)) as Hm.
 replace (batch_pre+7-batch_pre) with 7 in Hm by lia.
 unfold StoreUCharAsElement.sizeA in Hm. fsep_apply Hm.
 clear Hm.
 unfold u8_some_pre,some_pre.
 rewrite (eval_addr (RE_addr_of (LE_var "vacc")) (FET_alias "uint8x8_t")).
 c30_list_abs;c30_forget;entailer!;rewrite ?Z.quot_1_r in *;lia.
Qed.
