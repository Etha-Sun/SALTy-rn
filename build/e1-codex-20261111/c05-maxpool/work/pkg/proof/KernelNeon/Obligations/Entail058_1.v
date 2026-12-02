From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_58_1 : test_neon_entail_wit_58_1.
Proof. unfold test_neon_entail_wit_58_1;left;k_intro;rename g_2 into g;Exists g.
 assert(Hrem:k=kernel_elements_pre-9*(g+1))by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(c05_any_table _ _ _ _ _ _ _ _ _ _ _ _ _ (output_pixels_pre-output_pixels) HG ltac:(lia))as HT end.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite <-Hi in HT end.
 assert(HP:mp_ptr_present PT(input+8*(9*(g+1)+6))).
 { apply(c05_table_cell PT input kernel_elements_pre (9*(g+1)+6) HT);unfold mp_pointer_count;lia. }
 assert(Ei:i=input+8*(9*(g+1)+6)).
 { match goal with Hi:i=mp_table_read_cursor _ _ _ _ |- _=>rewrite Hi,c05_group_read_cursor by lia;reflexivity end. }
 change sizeof(PTR)with(8:Z).
 pose proof(c05_group_read_next input kernel_elements_pre(g+1)6 ltac:(lia)ltac:(lia))as Enext.
 change(mp_table_read_cursor input kernel_elements_pre(g+1)7=input+8*(9*(g+1)+6)+8)in Enext.
 rewrite Ei,Enext,(c05_group_selected_read PT input kernel_elements_pre(g+1)6)by lia.
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT _ HP).
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_58_1.
