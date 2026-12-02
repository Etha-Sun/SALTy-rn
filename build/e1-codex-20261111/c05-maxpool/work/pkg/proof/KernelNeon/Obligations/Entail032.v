From KernelNeon Require Import kernel_goal Tactics TableFacts VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_32 : test_neon_entail_wit_32.
Proof.
 unfold test_neon_entail_wit_32;right;k_intro.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia))as[HP HO]end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 rewrite <-Hi,<-Ho in HP;rewrite <-Hout in HO end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(HW:mp_window F first_i8 4).
 { match goal with H:first_i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H end.
 eapply c05_any_row_window;[exact HP|exact HK|lia|lia|left;reflexivity|lia|lia|lia]. }
 pose proof(c05_load_known4 F first_i8 R HW PreH1)as ER.
 match goal with H:first_i8=mp_row_cursor _ _ _ _ _ _ _ |- _=>rewrite H in ER end;subst R.
 match goal with |- context[mp_input_rest4 F ?Um first_i8]=>
 assert(Hmix:mp_mixed_window F Um first_i8 4)by(destruct HW as[Hp[Hn HC]];intros j Hj;left;apply HC;lia);
 pose proof(proj2(mp_input_array4 F Um first_i8 Hmix))as Hrestore end.
 assert(Hout:mp_write_window W first_o 4).
 { match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 unfold mp_input_buffer in Hrestore;sepcon_assoc_change;sep_apply Hrestore.
 match goal with |- context[mp_out W ?Omap]=>pose proof(mp_out_borrow_undef 4 W Omap first_o Hout)as Hborrow end.
 sep_apply Hborrow.
 rewrite <-c05_neon_first_full;unfold c05_neon_first,c05_neon_tree.
 unfold mp_input_mem,mp_write_rest.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor in *;lia]).
 all:change(Z.to_nat 4)with 4%nat;change(Z.of_nat 4)with(4:Z);exact(derivable1_refl _).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_32.
