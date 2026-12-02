From KernelRvv Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import WordFacts MemoryFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_12 : test_rvv_entail_wit_12.
Proof.
 unfold test_rvv_entail_wit_12;right;k_intro.
 change sizeof(CHAR)with(1:Z)in *;change sizeof(PTR)with(8:Z)in *.
 try match goal with Hb:k_ptr_base=input |- _=>rewrite Hb in * end.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG (output_pixels_pre-output_pixels)ltac:(lia)))as HP end.
 match goal with Hi:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Hi,<-Ho in HP end.
 assert(Hline:forall i,0<=i<mp_pointer_count kernel_elements_pre ->
 mp_c031_add(mp_ptr_get PT(input+8*i))(input_offset+4*channels_pre)).
 { intros i Hi;match goal with HG:mp_c031_geometry PT output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj2 HG)(output_pixels_pre-output_pixels)i ltac:(lia)Hi)as HH end.
 match goal with Ht:input=mp_table_at _ _ _,Ho:input_offset=mp_offset_at _ _ _ |- _=>rewrite <-Ht,<-Ho in HH end;exact HH. }
 assert(Hoffset:0<=input_offset).
 { match goal with H:input_offset=mp_offset_at _ _ _ |- _=>rewrite H end.
 unfold mp_offset_at;pose proof(mp_u64_bounded(input_offset_pre+input_pixel_stride_pre*(output_pixels_pre-output_pixels)))as HB;unfold mp_word64 in HB;lia. }
 assert(Hidx:0<=k<mp_pointer_count kernel_elements_pre)by(unfold mp_pointer_count;lia).
 match goal with HP:mp_pixel_readable_any F ?Um PT input input_offset kernel_elements_pre channels_pre |- _=>
 pose proof(c05_rvv_pixel_row F Um PT input input_offset kernel_elements_pre channels_pre k channel_chunk_offset vl HP Hline Hoffset Hidx ltac:(lia)ltac:(lia)ltac:(lia))as[Hwindow Haddr]end.
 assert(Hpresent:mp_ptr_present PT(input+(k+3)*8)).
 { destruct HP as[[Ht[Hn HC]]HR];replace(input+(k+3)*8)with(input+8*(k+3))by ring;apply HC;unfold mp_pointer_count;lia. }
 match goal with H:total_byte_offset=mp_u64(input_offset+channel_chunk_offset*4) |- _=>rewrite <-H in Haddr end.
 replace(k*8)with(8*k)in * by ring.
 replace((k+3)*8)with(8*(k+3))in * by ring.
 match goal with H:channel_chunk_offset=channels_pre-c |- _=>rewrite <-H end.
 match goal with H:ik0_base=mp_ptr_get PT _ |- _=>rewrite H end.
 rewrite Z.mul_1_r.
 sepcon_assoc_change;sep_apply(proj2(mp_ptr_data_pop PT _ Hpresent)).
 rewrite(mp_read_view F(mp_rvv_row_cursor PT input input_offset k channel_chunk_offset)vl ltac:(lia)Hwindow).
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_12.
