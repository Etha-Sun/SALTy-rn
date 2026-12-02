From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import KernelFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_89 : test_neon_entail_wit_89.
Proof.
 unfold test_neon_entail_wit_89;left;k_intro.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hg:0<=g)by assumption.
 assert(Hafter:mp_k_after kernel_elements_pre g=0)by
 (pose proof(mp_k_after_nonnegative kernel_elements_pre g);match goal with H:k=mp_k_after _ _ |- _=>lia end).
 pose proof(proj1(mp_k_after_finished kernel_elements_pre g HK Hg)Hafter)as Hextra.
 assert(Eg:g=mp_extra_groups kernel_elements_pre)by lia;subst g.
 replace(output_pixels_pre-(output_pixels-1))with((output_pixels_pre-output_pixels)+1)by ring.
 assert(Et:unsigned_last_nbits(unsigned_last_nbits input 64+input_increment_pre)64=
 mp_table_at input_pre input_increment_pre((output_pixels_pre-output_pixels)+1)).
 { rewrite unsigned_unsigned_add_l by lia.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite Hi end;apply mp_table_at_step. }
 assert(Eo:unsigned_last_nbits(unsigned_last_nbits output 64+output_increment_pre)64=
 mp_output_at output_pre output_increment_pre((output_pixels_pre-output_pixels)+1)).
 { rewrite unsigned_unsigned_add_l by lia.
 match goal with Ho:output=mp_output_at _ _ _ |- _=>rewrite Ho end;apply mp_output_at_step. }
 assert(Eoffset:unsigned_last_nbits(input_offset+input_pixel_stride_pre)64=
 mp_offset_at input_offset_pre input_pixel_stride_pre((output_pixels_pre-output_pixels)+1)).
 { match goal with Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite Ho end;apply mp_offset_at_step. }
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _,Hout:output=mp_output_at _ _ _ |- _=>
 pose proof(mp_pixel_pass_step F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi ltac:(lia))as Eout;
 rewrite <-Hi,<-Ho,<-Hout in Eout;rewrite Eout end.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_89.
