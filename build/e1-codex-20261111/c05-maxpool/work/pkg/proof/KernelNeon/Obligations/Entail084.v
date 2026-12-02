From KernelNeon Require Import kernel_goal Tactics TableFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_84 : test_neon_entail_wit_84.
Proof.
 unfold test_neon_entail_wit_84;right;k_intro;rename g_2 into g;Exists g.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG (output_pixels_pre-output_pixels) ltac:(lia)))as HP end.
 match goal with Hi:input=mp_table_at _ _ _ ,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho in HP end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hactive:9*(g+1)<kernel_elements_pre)by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 match goal with |- context[mp_input_rest4 F ?Um i7]=>
 assert(Hprev:mp_mixed_window F Um i7 4)by
 (match goal with H:i7=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end;
 eapply c05_any_row_mixed;[exact HP|exact HK|lia|lia|right;exact Hactive|lia|lia|lia]);
 assert(Hnext:mp_mixed_window F Um i8 4)by
 (match goal with H:i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end;
 eapply c05_any_row_mixed;[exact HP|exact HK|lia|lia|right;exact Hactive|lia|lia|lia]);
 pose proof(proj2(mp_input_array4 F Um i7 Hprev))as Hrestore;
 pose proof(proj1(mp_input_array4 F Um i8 Hnext))as Hview end.
 unfold mp_input_buffer in Hrestore,Hview;sepcon_assoc_change.
 sep_apply Hrestore;sep_apply Hview.
 try match goal with H:i7=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in * end.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor in *;lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_84.
