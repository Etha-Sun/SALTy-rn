Proof.
 unfold test_neon_return_wit_3. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hb:batch=8).
 { destruct(aligned_tail_cases batch ltac:(lia) ltac:(assumption))as[E|[E|[E|E]]];subst batch;cbn in *;congruence. }
 subst batch. change(Z.quot 8 4)with 2 in *.
 match goal with H:cm_ok _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as[HX[HY Hok]].
 match goal with HK:(k = _) |- _ => rewrite <- HK in * end.
 replace(Z.quot batch_pre 4+Z.quot batch_pre 4-2)with(Z.quot batch_pre 4+k)in * by lia.
 assert(H0:n_vst1_f32(n_vget_low_f32 R_7)=cm_piece 0 k 2 (Z.quot batch_pre 4) X Y).
 { rewrite store_low_slice.
 pose proof(neon_real_slice k 0 2 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_5 R_7)as Hslice. rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;try lia. }
 assert(H1:n_vst1_f32(n_vget_low_f32 R_8)=cm_piece 1 k 2 (Z.quot batch_pre 4) X Y).
 { rewrite store_low_slice.
 pose proof(neon_imag_slice k 0 2 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_6 R_8)as Hslice. rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;try lia. }
 rewrite H0,H1.
 sep_apply(all_to_input input_a_pre (Z.quot batch_pre 2+3) X).
 sep_apply(all_to_input input_b_pre (Z.quot batch_pre 2+3) Y).
 replace or with(output_pre+k*4)by lia.
 replace oi with((output_pre+Z.quot batch_pre 4*4)+k*4)by lia.
 sep_apply(join_cm_block output_pre 0 k 2 (Z.quot batch_pre 4) X Y ltac:(lia) ltac:(lia)).
 sep_apply(join_cm_block (output_pre+Z.quot batch_pre 4*4) 1 k 2 (Z.quot batch_pre 4) X Y ltac:(lia) ltac:(lia)).
 replace(k+2)with(Z.quot batch_pre 4)by lia.
 rewrite !FloatArray.undef_full_empty. entailer!.
Qed.
