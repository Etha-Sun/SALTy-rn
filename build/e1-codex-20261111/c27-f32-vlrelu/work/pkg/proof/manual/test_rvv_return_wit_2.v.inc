Proof.
  unfold test_rvv_return_wit_2. right. pre_process.
  assert (i=n) by lia. subst i. rewrite Z.sub_diag.
  rewrite FloatArray.undef_full_empty. entailer!.
Qed.
