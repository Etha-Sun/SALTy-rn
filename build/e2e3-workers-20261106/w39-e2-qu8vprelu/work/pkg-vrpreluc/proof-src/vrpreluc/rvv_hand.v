Lemma proof_of_xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_2 : xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_2.
Proof.
  unfold xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_2; left; intros.
  prop_apply (uchar_full_range input_a_pre batch_pre A).
  Intros.
  replace (input_a_pre - input_a_pre) with 0 by lia.
  Exists retval.
  entailer!.
  - chunk_rewrite_r 0 zpa (b0 - zpb) zpo rpm nm mn mx A.
    rewrite Z.add_0_l. rewrite sizeof_uchar, Z.mul_1_r. entailer!.
  - exact magic_bits32.
Qed.

Lemma proof_of_xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_1 : xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_1.
Proof.
  unfold xnn_qu8_vrpreluc_ukernel__rvv_u1v_entail_wit_1; left; intros.
  prop_apply (uchar_full_range input_a_pre batch_pre A).
  Intros.
  subst slope magic_bias_less_output_zero_point.
  rewrite ?sizeof_uchar, ?Z.mul_1_r in *.
  replace (input_a - input_a_pre) with k_2 by lia.
  Exists (k_2 + retval_2).
  entailer!.
  - chunk_rewrite_r k_2 zpa (b0 - zpb) zpo rpm nm mn mx A.
    rewrite (rpreluc_list_sublist_split zpa (b0 - zpb) zpo rpm nm mn mx A k_2 retval_2) by lia.
    assert (Hout : output = output_pre + k_2) by lia.
    rewrite Hout.
    pose proof (rv_uchar_merge output_pre k_2 retval_2
      (rpreluc_list zpa (b0 - zpb) zpo rpm nm mn mx (sublist 0 k_2 A))
      (rpreluc_list zpa (b0 - zpb) zpo rpm nm mn mx (sublist k_2 (k_2 + retval_2) A))
      ltac:(lia) ltac:(lia)) as Hm.
    sep_apply Hm.
    entailer!.
Qed.

Lemma proof_of_xnn_qu8_vrpreluc_ukernel__rvv_u1v_return_wit_1 : xnn_qu8_vrpreluc_ukernel__rvv_u1v_return_wit_1.
Proof.
  unfold xnn_qu8_vrpreluc_ukernel__rvv_u1v_return_wit_1; left; intros.
  assert (Hk : k = batch_pre) by lia.
  assert (Hb : batch = 0) by lia.
  rewrite Hb, Hk.
  rewrite UCharArray.undef_full_empty.
  rewrite (sublist_self A batch_pre) by lia.
  entailer!.
Qed.
