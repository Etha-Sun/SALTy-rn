From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_21_1 : test_neon_entail_wit_21_1.
Proof. unfold test_neon_entail_wit_21_1;left;k_intro.
 match goal with HG:mp_geometry_any F ?Umap PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(c05_any_table _ _ _ _ _ _ _ _ _ _ _ _ _ (output_pixels_pre-output_pixels) HG ltac:(lia))as HT end.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite <-Hi in HT end.
 assert(HP:mp_ptr_present PT(input+8*8)).
 { apply(c05_table_cell PT input kernel_elements_pre 8 HT);unfold mp_pointer_count;lia. }
 assert(Ei:i=input+8*8).
 { match goal with Hi:i=mp_table_read_cursor _ _ _ _ |- _=>rewrite Hi,c05_read_cursor by lia;reflexivity end. }
 change sizeof(PTR)with(8:Z).
 pose proof(c05_read_next input kernel_elements_pre 8 ltac:(lia)ltac:(lia))as Enext.
 change(mp_table_read_cursor input kernel_elements_pre 0 9=input+8*8+8)in Enext.
 rewrite Ei,Enext,(c05_selected_read PT input kernel_elements_pre 8) by lia.
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT _ HP).
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_21_1.
