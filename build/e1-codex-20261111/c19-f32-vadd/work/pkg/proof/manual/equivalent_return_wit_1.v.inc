Proof.
 unfold equivalent_return_wit_1. right. pre_process.
 pose proof (outputs_related_self (Z.quot batch_pre 4) _
 (add_values_length (Z.quot batch_pre 4) X Y PreH3)) as HR.
 pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
 entailer!.
Qed.
