From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import WordFacts MemoryFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_4 : test_neon_entail_wit_4.
Proof.
 unfold test_neon_entail_wit_4;left;k_intro.
 rewrite Z.sub_diag,mp_output_at_zero,mp_table_at_zero,mp_offset_at_zero by assumption.
 assert(HP:mp_ptr_present PT input_pre).
 { pose proof(c05_any_table F _ PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre 0 PreH14 ltac:(lia))as HT.
   rewrite mp_table_at_zero in HT by assumption.
   pose proof(c05_table_cell PT input_pre kernel_elements_pre 0 HT ltac:(unfold mp_pointer_count;lia))as HC.
   rewrite Z.mul_0_r,Z.add_0_r in HC;exact HC. }
 unfold mp_pixel_before;cbn[mp_finish_pixels].
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT input_pre HP);entailer!.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_4.
