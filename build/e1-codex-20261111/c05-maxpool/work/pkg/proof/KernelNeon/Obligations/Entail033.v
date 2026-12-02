From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts WriteFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_33 : test_neon_entail_wit_33.
Proof.
 unfold test_neon_entail_wit_33;right;k_intro.
 change sizeof(FLOAT)with(4:Z)in *.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1 HG)as Hnd;pose proof(proj2(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HO end.
 match goal with Hout:output=mp_output_at _ _ _ |- _=>rewrite <-Hout in HO end.
 assert(Hout:mp_write_window W first_o 4).
 { match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 rewrite c05_neon_store_pass.
 unfold mp_write_rest;change(Z.to_nat 4)with 4%nat.
 change(4-4)with(0:Z);rewrite FloatArray.undef_full_empty.
 match goal with |- context[mp_out(mp_addr_pop_window W first_o 4)?Omap]=>
 pose proof(mp_out_window_writeback 4 W Omap first_o
 (fun j=>mp_after_groups F PT input input_offset kernel_elements_pre 0(channels_pre-first_c+j)lo hi)Hnd Hout)as Hback;
 assert(Eupdate:mp_write_n Omap first_o 4(fun j=>mp_after_groups F PT input input_offset kernel_elements_pre 0(channels_pre-first_c+j)lo hi)=
 mp_pass_partial F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre channels_pre 0(channels_pre-first_c+4)lo hi)by
 (lazymatch goal with |- ?lhs = ?rhs=>change(mp_write Omap first_o 4(fun j=>mp_after_groups F PT input input_offset kernel_elements_pre 0(channels_pre-first_c+j)lo hi)=rhs)end;
 match goal with H:first_o=mp_output_cursor _ _ |- _=>rewrite H end;
 unfold mp_output_cursor,mp_pass_partial;cbn[Z.eqb];apply mp_write_append;lia)end.
 change(Z.of_nat 4)with(4:Z)in Hback.
 sepcon_assoc_change;sep_apply Hback;rewrite Eupdate.
 replace(channels_pre-(first_c-4))with(channels_pre-first_c+4)by ring.
 entailer_with ltac:(first[assumption|unfold mp_row_cursor,mp_output_cursor in *;lia]).
 all:pose proof(Z.rem_add(channels_pre-first_c)1 4 ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;lia))as Erem;
 change(Z.rem(channels_pre-first_c+4)4=Z.rem(channels_pre-first_c)4)in Erem;
 rewrite Erem;assumption.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_33.
