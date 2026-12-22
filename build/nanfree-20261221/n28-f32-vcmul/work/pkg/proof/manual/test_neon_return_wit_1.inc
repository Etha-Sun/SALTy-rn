Proof.
 unfold test_neon_return_wit_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(Hb:batch=12).
 { destruct(aligned_tail_cases batch ltac:(lia) ltac:(assumption))as[E|[E|[E|E]]];subst batch;cbn in *;congruence. }
 subst batch. change(Z.quot 12 4)with 3 in *.
 match goal with H:cm_len _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as[HX HY].
 match goal with HK:(k = _) |- _ => rewrite <- HK in * end.
 replace(Z.quot batch_pre 4+Z.quot batch_pre 4-3)with(Z.quot batch_pre 4+k)in * by lia.
 assert(H00:fp_eqv (n_vst1_f32(n_vget_low_f32 R_7)) (cm_piece 0 k 2 (Z.quot batch_pre 4) X Y)).
 { rewrite store_low_slice.
 pose proof(neon_real_slice k 0 2 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_5 R_7)as Hslice.
 rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;lia. }
 assert(H02:fp_eqv (n_vst1_lane_f32(n_vget_high_f32 R_7)0) (cm_piece 0 (k+2) 1 (Z.quot batch_pre 4) X Y)).
 { rewrite store_lane_high_slice.
 pose proof(neon_real_slice k 2 1 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_5 R_7)as Hslice.
  apply Hslice;try eassumption;lia. }
 assert(H10:fp_eqv (n_vst1_f32(n_vget_low_f32 R_8)) (cm_piece 1 k 2 (Z.quot batch_pre 4) X Y)).
 { rewrite store_low_slice.
 pose proof(neon_imag_slice k 0 2 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_6 R_8)as Hslice.
 rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;lia. }
 assert(H12:fp_eqv (n_vst1_lane_f32(n_vget_high_f32 R_8)0) (cm_piece 1 (k+2) 1 (Z.quot batch_pre 4) X Y)).
 { rewrite store_lane_high_slice.
 pose proof(neon_imag_slice k 2 1 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_6 R_8)as Hslice.
  apply Hslice;try eassumption;lia. }
 assert(HR1:fp_eqv (Lr_2++n_vst1_f32(n_vget_low_f32 R_7)) (cm_piece 0 0 (k+2) (Z.quot batch_pre 4) X Y))
  by(apply fp_eqv_cm_app;[lia|lia|assumption|exact H00]).
 assert(HR2:fp_eqv ((Lr_2++n_vst1_f32(n_vget_low_f32 R_7))++n_vst1_lane_f32(n_vget_high_f32 R_7)0) (cm_piece 0 0 (k+2+1) (Z.quot batch_pre 4) X Y))
  by(apply fp_eqv_cm_app;[lia|lia|exact HR1|exact H02]).
 assert(HI1:fp_eqv (Li_2++n_vst1_f32(n_vget_low_f32 R_8)) (cm_piece 1 0 (k+2) (Z.quot batch_pre 4) X Y))
  by(apply fp_eqv_cm_app;[lia|lia|assumption|exact H10]).
 assert(HI2:fp_eqv ((Li_2++n_vst1_f32(n_vget_low_f32 R_8))++n_vst1_lane_f32(n_vget_high_f32 R_8)0) (cm_piece 1 0 (k+2+1) (Z.quot batch_pre 4) X Y))
  by(apply fp_eqv_cm_app;[lia|lia|exact HI1|exact H12]).
 replace(k+2+1)with(Z.quot batch_pre 4)in HR2,HI2 by lia.
 sep_apply(all_to_input input_a_pre (Z.quot batch_pre 2+3) X).
 sep_apply(all_to_input input_b_pre (Z.quot batch_pre 2+3) Y).
 replace or with(output_pre+k*4)by lia.
 replace oi with((output_pre+Z.quot batch_pre 4*4)+k*4)by lia.
 sep_apply(merge_output output_pre k 2 Lr_2 (n_vst1_f32(n_vget_low_f32 R_7)) ltac:(lia) ltac:(lia)).
 sep_apply(merge_output (output_pre+Z.quot batch_pre 4*4) k 2 Li_2 (n_vst1_f32(n_vget_low_f32 R_8)) ltac:(lia) ltac:(lia)).
 replace(output_pre+k*4+2*4)with(output_pre+(k+2)*4)by lia.
 replace(output_pre+Z.quot batch_pre 4*4+k*4+2*4)with((output_pre+Z.quot batch_pre 4*4)+(k+2)*4)by lia.
 sep_apply(merge_output output_pre (k+2) 1 (Lr_2++n_vst1_f32(n_vget_low_f32 R_7)) (n_vst1_lane_f32(n_vget_high_f32 R_7)0) ltac:(lia) ltac:(lia)).
 sep_apply(merge_output (output_pre+Z.quot batch_pre 4*4) (k+2) 1 (Li_2++n_vst1_f32(n_vget_low_f32 R_8)) (n_vst1_lane_f32(n_vget_high_f32 R_8)0) ltac:(lia) ltac:(lia)).
 replace(k+2+1)with(Z.quot batch_pre 4)by lia.
 Exists ((Li_2++n_vst1_f32(n_vget_low_f32 R_8))++n_vst1_lane_f32(n_vget_high_f32 R_8)0).
 Exists ((Lr_2++n_vst1_f32(n_vget_low_f32 R_7))++n_vst1_lane_f32(n_vget_high_f32 R_7)0).
 rewrite !FloatArray.undef_full_empty. entailer!.
Qed.
