Proof.
  unfold test_rvv_entail_wit_2. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  rewrite rvv_block_values by lia.
  assert (E : Z.quot (a_ptr - input_a_pre) 4 = k_2).
  { replace (a_ptr-input_a_pre) with (k_2*4) by lia. rewrite Z.quot_mul by lia. reflexivity. }
  rewrite E. rewrite <- PreH12.
  replace (Zlength X - n) with k_2 by lia.
  replace (Zlength X - (n - 32)) with (k_2 + 32) by lia.
  rewrite mul_values_append by lia. entailer!.
Qed.
