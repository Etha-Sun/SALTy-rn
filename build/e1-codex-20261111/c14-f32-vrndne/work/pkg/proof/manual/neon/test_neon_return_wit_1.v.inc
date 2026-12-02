Proof.
  unfold test_neon_return_wit_1. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hb : batch=12).
  { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
    subst batch; cbn in *; congruence. }
  subst batch. change (Z.quot 12 4) with 3 in *.
  fold magic_vector in *. fold (neon_block R R_2).
  set (B := neon_block R R_2).
  set (LO := n_vst1_f32 (n_vget_low_f32 B)).
  set (HI := n_vst1_lane_f32 (n_vget_high_f32 B) 0).
  assert (HC2 : neon_chunk k 2 X LO).
  { unfold LO, B. rewrite store_low_slice.
    replace k with (k+0) at 1 by lia.
    apply neon_block_chunk_slice with (u:=3); try assumption; try lia.
    replace k with (Z.quot batch_pre 4-3) by lia. exact PreH4. }
  assert (HC1 : neon_chunk (k+2) 1 X HI).
  { unfold HI, B. rewrite store_lane_high_slice.
    replace 3 with (2+1) by lia.
    apply neon_block_chunk_slice with (u:=3); try assumption; try lia.
    replace k with (Z.quot batch_pre 4-3) by lia. exact PreH4. }
  assert (HV2 : neon_values (k+2) X (Y_2++LO)).
  { apply neon_values_append; try assumption; lia. }
  assert (HV3 : neon_values ((k+2)+1) X ((Y_2++LO)++HI)).
  { apply neon_values_append; try assumption; lia. }
  sep_apply (mixed_to_input input_pre (Z.quot batch_pre 4) X ltac:(lia) ltac:(lia)).
  replace output with (output_pre+k*4) by lia.
  sep_apply (merge_output output_pre k 2 Y_2 LO ltac:(lia) ltac:(lia)).
  replace (output_pre+k*4+2*4) with (output_pre+(k+2)*4) by lia.
  sep_apply (merge_output output_pre (k+2) 1 (Y_2++LO) HI ltac:(lia) ltac:(lia)).
  replace (Z.quot batch_pre 4) with ((k+2)+1) by lia.
  Exists ((Y_2++LO)++HI).
  all: try rewrite FloatArray.undef_full_empty; entailer!; lia.
Qed.
