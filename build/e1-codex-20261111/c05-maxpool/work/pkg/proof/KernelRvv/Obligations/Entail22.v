From NeonLib Require Import NeonLib.
From KernelRvv Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import C017 KernelWrite WindowFacts WriteFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_22 : test_rvv_entail_wit_22.
Proof.
 unfold test_rvv_entail_wit_22;right;k_intro.
 change sizeof(FLOAT)with(4:Z)in *.
 assert(Elo:vmin=lo).
 { match goal with H:bits32 vmin=bits32 lo |- _=>
 pose proof(f_equal fp32_of_bits H)as HE;change(fp32_of_bits(bits_of_fp32 vmin)=fp32_of_bits(bits_of_fp32 lo))in HE;
 rewrite !mp_fp32_of_bits_of_fp32 in HE;exact HE end. }
 assert(Ehi:vmax=hi).
 { match goal with H:bits32 vmax=bits32 hi |- _=>
 pose proof(f_equal fp32_of_bits H)as HE;change(fp32_of_bits(bits_of_fp32 vmax)=fp32_of_bits(bits_of_fp32 hi))in HE;
 rewrite !mp_fp32_of_bits_of_fp32 in HE;exact HE end. }
 subst vmin vmax.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hoffset:0<=input_offset).
 { match goal with H:input_offset=mp_offset_at _ _ _ |- _=>rewrite H end.
 unfold mp_offset_at;pose proof(mp_u64_bounded(input_offset_pre+input_pixel_stride_pre*(output_pixels_pre-output_pixels)))as HB;unfold mp_word64 in HB;lia. }
 assert(Hline:forall row,0<=row<mp_pointer_count kernel_elements_pre->
 mp_c031_add(mp_ptr_get PT(input+8*row))(input_offset+4*channels_pre)).
 { intros row Hr;match goal with H:mp_c031_geometry PT output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 H)(output_pixels_pre-output_pixels)row ltac:(lia)Hr)as HH end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho in HH end;exact HH. }
 assert(HB:forall row,0<=row<mp_pointer_count kernel_elements_pre->
 mp_u64(mp_ptr_get PT(input+8*row)+input_offset)=mp_ptr_get PT(input+8*row)+input_offset).
 { intros row Hr;apply mp_c031_u64;eapply mp_c031_prefix;[apply Hline;exact Hr|lia]. }
 match goal with HC:mp_c017 F PT output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre lo hi |- _=>
 destruct HC as[HL[HH HN]]end.
 assert(HNlocal:forall row j,0<=row<mp_pointer_count kernel_elements_pre ->0<=j<vl ->
 isnan(c05_raw_word F PT input input_offset(channel_chunk_offset+j)row)=false).
 { intros row j Hr Hj.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite Hi,Ho end.
 apply HN;lia. }
 rewrite(c05_rvv_store_clamped F PT input input_offset kernel_elements_pre channel_chunk_offset vl lo hi V ltac:(lia) PreH36).
 rewrite(c017_numeric_chunk F PT input input_offset kernel_elements_pre channel_chunk_offset vl lo hi HK ltac:(lia)HL HH HNlocal HB).

 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1 HG)as Hnd;pose proof(proj2(proj2 HG(output_pixels_pre-output_pixels)ltac:(lia)))as HO end.
 match goal with H:output=mp_output_at _ _ _ |- _=>rewrite <-H in HO end.
 assert(Hwin:mp_write_window W out_ptr vl).
 { match goal with H:out_ptr=mp_output_cursor _ _ |- _=>rewrite H end.
 unfold mp_output_cursor;eapply mp_write_window_suffix;[exact HO|lia|lia|lia]. }
 match goal with |- context[mp_write_rest W ?Omap out_ptr vl]=>
 pose proof(mp_out_window_writeback(Z.to_nat vl)W Omap out_ptr
 (fun j=>mp_result_lane F PT input input_offset kernel_elements_pre(channel_chunk_offset+j)lo hi)Hnd
 ltac:(rewrite Z2Nat.id by lia;exact Hwin))as Hback;
 assert(Eupdate:mp_write_n Omap out_ptr(Z.to_nat vl)
 (fun j=>mp_result_lane F PT input input_offset kernel_elements_pre(channel_chunk_offset+j)lo hi)=
 mp_final_partial F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre(channel_chunk_offset+vl)lo hi)by
 (change(mp_write Omap out_ptr vl(fun j=>mp_result_lane F PT input input_offset kernel_elements_pre(channel_chunk_offset+j)lo hi)=
 mp_final_partial F PT
 (mp_pixel_before F PT old input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre kernel_elements_pre channels_pre(output_pixels_pre-output_pixels)lo hi)
 input input_offset output kernel_elements_pre(channel_chunk_offset+vl)lo hi);
 match goal with H:out_ptr=mp_output_cursor _ _ |- _=>rewrite H end;
 unfold mp_final_partial,mp_output_cursor;apply mp_write_append;lia)end.
 rewrite Z2Nat.id in Hback by lia;unfold mp_write_rest,mp_input_mem.
 sepcon_assoc_change;sep_apply Hback;rewrite Eupdate.
 entailer_with ltac:(first[assumption|unfold mp_output_cursor in *;lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_22.
