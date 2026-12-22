Proof.
  unfold equivalent_return_wit_1. left. pre_process.
  pose proof (lrelu_related_outputs (batch_pre ÷ 4) c X L_2 PreH11 PreH2 PreH3) as HR.
  pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
  Exists L_2 (lrelu_values c (sublist 0 (batch_pre ÷ 4) X)).
  entailer!.
Qed.
