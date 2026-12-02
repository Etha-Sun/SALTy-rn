From KernelNeon Require Import kernel_goal Tactics TableFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_23 : test_neon_entail_wit_23.
Proof.
 unfold test_neon_entail_wit_23;right;k_intro.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG (output_pixels_pre-output_pixels) ltac:(lia)))as HP end.
 rewrite <-PreH20,<-PreH21 in HP.
 assert(HK:0<=kernel_elements_pre)by(unfold mp_word64 in PreH6;lia).
 match goal with |- context[mp_input_rest4 F ?Um first_i0] =>
 assert(Hmix:mp_mixed_window F Um first_i0 4)by
 (rewrite PreH28;eapply c05_any_row_mixed;[exact HP|exact HK|lia|lia|left;reflexivity|lia|lia|lia]);
 pose proof(proj1(mp_input_array4 F Um first_i0 Hmix))as Hview end.
 unfold mp_input_buffer in Hview;unfold mp_input_mem;sepcon_assoc_change.
 sep_apply Hview;entailer!.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_23.
