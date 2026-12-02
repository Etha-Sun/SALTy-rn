Proof.
  unfold test_neon_entail_wit_1. right. pre_process.
  rewrite Z.sub_diag. replace (sublist 0 0 X) with (@nil fp32) by reflexivity.
  change (lrelu_values c []) with (@nil fp32). entailer!.
Qed.
