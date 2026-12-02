Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
 unfold equivalent_return_wit_1;left;pre_process.
 prop_apply (FloatArray.full_Zlength input_a_pre (Z.quot batch_pre 4) X). Intros.
 prop_apply (FloatArray.full_Zlength input_b_pre (Z.quot batch_pre 4) Y). Intros.
 assert (HR:outputs_related (Z.quot batch_pre 4) (neon_min_values 1 (Z.quot batch_pre 4) X Y) (min_values (Z.quot batch_pre 4) X Y)) by (apply neon_rvv_outputs_related;auto;lia).
 pose proof (comparison_result_related _ _ _ _ HR PreH1) as Hret.
 Exists (neon_min_values 1 (Z.quot batch_pre 4) X Y) (min_values (Z.quot batch_pre 4) X Y).
 entailer!.
Qed.
