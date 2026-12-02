Lemma proof_of_xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_2 : xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_2.
Proof.
  unfold xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_2; left; intros.
  prop_apply (uchar_full_range input_a_pre batch_pre A).
  prop_apply (uchar_full_range input_b_pre batch_pre B).
  Intros.
  replace (input_a_pre - input_a_pre) with 0 by lia.
  replace (input_b_pre - input_b_pre) with 0 by lia.
  Exists retval.
  entailer!.
  - chunk_rewrite 0 zpa zpb zpo pm nm mn mx A B.
    rewrite Z.add_0_l. rewrite sizeof_uchar, Z.mul_1_r. entailer!.
  - exact magic_bits32.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_1 : xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_1.
Proof.
  unfold xnn_qu8_vprelu_ukernel__rvv_u1v_entail_wit_1; left; intros.
  prop_apply (uchar_full_range input_a_pre batch_pre A).
  prop_apply (uchar_full_range input_b_pre batch_pre B).
  Intros.
  subst magic_bias_less_output_zero_point.
  rewrite sizeof_uchar, Z.mul_1_r in PreH35, PreH42, PreH43.
  replace (input_a - input_a_pre) with k_2 by lia.
  replace (input_b - input_b_pre) with k_2 by lia.
  Exists (k_2 + retval_2).
  entailer!.
  - chunk_rewrite k_2 zpa zpb zpo pm nm mn mx A B.
    rewrite (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B k_2 retval_2) by lia.
    rewrite sizeof_uchar, Z.mul_1_r.
    assert (Hout : output = output_pre + k_2) by lia.
    rewrite Hout.
    pose proof (rv_uchar_merge output_pre k_2 retval_2
      (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k_2 A) (sublist 0 k_2 B))
      (prelu_list zpa zpb zpo pm nm mn mx (sublist k_2 (k_2 + retval_2) A) (sublist k_2 (k_2 + retval_2) B))
      ltac:(lia) ltac:(lia)) as Hm.
    sep_apply Hm.
    replace (output_pre + k_2 + retval_2) with (output_pre + k_2 + retval_2) by lia.
    entailer!.
  - rewrite !sizeof_uchar. lia.
  - rewrite !sizeof_uchar. lia.
  - rewrite !sizeof_uchar. lia.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__rvv_u1v_return_wit_1 : xnn_qu8_vprelu_ukernel__rvv_u1v_return_wit_1.
Proof.
  unfold xnn_qu8_vprelu_ukernel__rvv_u1v_return_wit_1; left; intros.
  assert (Hk : k = batch_pre) by lia.
  assert (Hb : batch = 0) by lia.
  rewrite Hb, Hk.
  rewrite UCharArray.undef_full_empty.
  rewrite (sublist_self A batch_pre) by lia.
  rewrite (sublist_self B batch_pre) by lia.
  entailer!.
Qed.
