From KernelNeon Require Import kernel_goal Tactics TableFacts VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_73 : test_neon_entail_wit_73.
Proof.
 unfold test_neon_entail_wit_73;right;k_intro;rename g_2 into g;Exists g.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia))as[HP HO]end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 rewrite <-Hi,<-Ho in HP;rewrite <-Hout in HO end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hactive:9*(g+1)<kernel_elements_pre)by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 assert(HW:mp_window F i8 4).
 { match goal with H:i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end.
 eapply c05_any_row_window;[exact HP|exact HK|lia|lia|right;exact Hactive|lia|lia|lia]. }
 pose proof(c05_load_known4 F i8 R HW PreH1)as ER.
 match goal with H:i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in ER end;subst R.
 match goal with |- context[mp_input_rest4 F ?Um i8]=>
 assert(Hmix:mp_mixed_window F Um i8 4)by(destruct HW as[Hp[Hn HC]];intros j Hj;left;apply HC;lia);
 pose proof(proj2(mp_input_array4 F Um i8 Hmix))as Hrestore end.
 assert(Hout:mp_write_window W o 4).
 { match goal with H:o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 unfold mp_input_buffer in Hrestore;sepcon_assoc_change;sep_apply Hrestore.
 match goal with |- context[mp_out W ?Omap]=>pose proof(proj1(mp_out_mixed_window 4 W Omap o Hout))as Hborrow end.
 sep_apply Hborrow.
 unfold mp_input_mem,mp_write_rest,mp_output_cells4.
 try match goal with H:i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in * end.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor in *;lia]).
 all:change(Z.to_nat 4)with 4%nat;change(Z.of_nat 4)with(4:Z);exact(derivable1_refl _).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_73.
