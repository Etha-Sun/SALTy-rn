From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_46 : test_neon_entail_wit_46.
Proof. unfold test_neon_entail_wit_46;left;k_intro;rename g_2 into g;Exists g.
 assert(Hrem:k=kernel_elements_pre-9*(g+1))by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(c05_any_table _ _ _ _ _ _ _ _ _ _ _ _ _ (output_pixels_pre-output_pixels) HG ltac:(lia))as HT end.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite <-Hi in HT end.
 assert(HP:mp_ptr_present PT(input+8*(9*(g+1)))).
 { apply(c05_table_cell PT input kernel_elements_pre (9*(g+1)) HT);unfold mp_pointer_count;lia. }
 assert(Ei:i=input+8*(9*(g+1))).
 { match goal with Hi:i=mp_table_cursor _ _ _ |- _=>rewrite Hi end.
 unfold mp_table_cursor;rewrite mp_consumed_next_group by
 (try(unfold mp_word64 in *);try lia;unfold mp_k_after;lia);reflexivity. }
 change sizeof(PTR)with(8:Z).
 rewrite Ei,c05_group_first_cursor,c05_group_row_zero.
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT _ HP).
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_46.
