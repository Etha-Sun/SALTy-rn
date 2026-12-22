Proof.
  unfold test_neon_entail_wit_1. right. pre_process.
  rewrite Z.sub_diag. entailer!. apply lrelu_related_zero.
Qed.
