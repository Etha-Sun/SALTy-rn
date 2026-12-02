From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import WordFacts KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_24 : test_rvv_entail_wit_24.
Proof.
 unfold test_rvv_entail_wit_24;left;k_intro.
 change sizeof(CHAR)with(1:Z).
 assert(EC:c=0)by lia;subst c.
 rewrite Z.sub_0_r in PreH28;subst channel_chunk_offset.
 replace(output_pixels_pre-(output_pixels-1))with((output_pixels_pre-output_pixels)+1)by ring.
 pose proof(mp_c031_outer_addresses PT output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre (output_pixels_pre-output_pixels) PreH17 ltac:(lia))as[Et Eo].
 pose proof(mp_c031_outer_addresses PT output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre ((output_pixels_pre-output_pixels)+1) PreH17 ltac:(lia))as[EtN EoN].
 assert(Eoffset:unsigned_last_nbits(input_offset+input_pixel_stride_pre)64=
 mp_offset_at input_offset_pre input_pixel_stride_pre((output_pixels_pre-output_pixels)+1)).
 { rewrite PreH22;apply mp_offset_at_step. }
 assert(Eout:mp_final_partial F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre channels_pre lo hi=
 mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre((output_pixels_pre-output_pixels)+1)lo hi).
 { change(mp_pass_complete F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre channels_pre(mp_extra_groups kernel_elements_pre)lo hi=mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre((output_pixels_pre-output_pixels)+1)lo hi).
 rewrite PreH21,PreH22,PreH23;apply mp_pixel_pass_step;lia. }
 rewrite Eout.
 rewrite Z.mul_1_r.
 entailer_with ltac:(first[assumption|rewrite ?PreH21,?PreH23,?Et,?Eo,?EtN,?EoN;lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_24.
