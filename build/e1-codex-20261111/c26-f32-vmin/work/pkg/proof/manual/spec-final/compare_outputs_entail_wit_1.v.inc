Lemma proof_of_compare_outputs_entail_wit_1 : compare_outputs_entail_wit_1.
Proof.
  unfold compare_outputs_entail_wit_1. right. pre_process. entailer!.
  apply prefix_related_zero.
Qed.
