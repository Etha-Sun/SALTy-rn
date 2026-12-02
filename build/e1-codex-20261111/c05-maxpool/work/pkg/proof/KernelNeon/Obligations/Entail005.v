From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_5 : test_neon_entail_wit_5.
Proof. unfold test_neon_entail_wit_5;left;k_intro.
 match goal with HG:mp_geometry_any F ?Umap PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(c05_any_table _ _ _ _ _ _ _ _ _ _ _ _ _ (output_pixels_pre-output_pixels) HG ltac:(lia))as HT end.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite <-Hi in HT end.
 assert(HP:mp_ptr_present PT input).
 { pose proof(c05_table_cell PT input kernel_elements_pre 0 HT ltac:(unfold mp_pointer_count;lia))as HC.
 rewrite Z.mul_0_r,Z.add_0_r in HC;exact HC. }
 subst i;change sizeof(PTR)with(8:Z);rewrite c05_first_cursor,c05_row_zero.
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT input HP);entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_5.
