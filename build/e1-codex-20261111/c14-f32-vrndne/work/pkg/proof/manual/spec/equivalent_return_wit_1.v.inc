Proof.
  unfold equivalent_return_wit_1. right. pre_process.
  pose proof (neon_rvv_outputs_related (Z.quot batch_pre 4) X Y PreH2 PreH3) as HR.
  pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
  entailer!.
Qed.
