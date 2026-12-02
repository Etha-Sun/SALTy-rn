From KernelNeon Require Import kernel_goal Tactics TableFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_66 : test_neon_entail_wit_66.
Proof.
 unfold test_neon_entail_wit_66;right;k_intro;rename g_2 into g;Exists g.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG (output_pixels_pre-output_pixels) ltac:(lia)))as HP end.
 match goal with Hi:input=mp_table_at _ _ _ ,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho in HP end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hactive:9*(g+1)<kernel_elements_pre)by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 assert(HW:mp_window F i1 4).
 { match goal with H:i1=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end.
 eapply c05_any_row_window;[exact HP|exact HK|lia|lia|right;exact Hactive|lia|lia|lia]. }
 pose proof(c05_load_known4 F i1 R HW PreH1)as ER.
 subst R.
 match goal with |- context[mp_input_rest4 F ?Um i1]=>
 assert(Hprev:mp_mixed_window F Um i1 4)by
 (destruct HW as[Hp[Hn HC]];intros j Hj;left;apply HC;lia);
 assert(Hnext:mp_mixed_window F Um i2 4)by
 (match goal with H:i2=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end;
 eapply c05_any_row_mixed;[exact HP|exact HK|lia|lia|right;exact Hactive|lia|lia|lia]);
 pose proof(proj2(mp_input_array4 F Um i1 Hprev))as Hrestore;
 pose proof(proj1(mp_input_array4 F Um i2 Hnext))as Hview end.
 unfold mp_input_buffer in Hrestore,Hview;sepcon_assoc_change.
 sep_apply Hrestore;sep_apply Hview.
 match goal with H:i1=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor in *;lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_66.
