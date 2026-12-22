Proof.
 unfold equivalent_return_wit_1. right. pre_process.
 pose proof (div_related_outputs (Z.quot batch_pre 4) X Y L_2 PreH3 PreH4) as HR.
 pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
 entailer!.
Qed.
