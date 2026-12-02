Proof.
 unfold equivalent_return_wit_1. left. pre_process.
 prop_apply (FloatArray.full_Zlength input_a_pre (batch_pre ÷ 4) X).
 prop_apply (FloatArray.full_Zlength input_b_pre (batch_pre ÷ 4) B). Intros.
 assert (HR : outputs_related (batch_pre ÷ 4) (max_values 1 (batch_pre ÷ 4) X B) (max_values 0 (batch_pre ÷ 4) X B)).
 { apply neon_rvv_outputs_related; assumption || lia. }
 pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
 Exists (max_values 1 (batch_pre ÷ 4) X B) (max_values 0 (batch_pre ÷ 4) X B).
 entailer!.
Qed.
