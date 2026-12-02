Proof.
  unfold test_neon_return_wit_3. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (Hb : batch=8).
  { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
    subst batch; cbn in *; congruence. }
  subst batch. change (Z.quot 8 4) with 2 in *.
  fold magic_vector in *. fold (neon_block R R_2).
  assert (HC : neon_chunk k 2 X (n_vst1_f32 (n_vget_low_f32 (neon_block R R_2)))).
  { rewrite store_low_slice.
    replace k with (k+0) at 1 by lia.
    apply neon_block_chunk_slice with (u:=3); try assumption; try lia.
    replace k with (Z.quot batch_pre 4-2) by lia. exact PreH3. }
  assert (HV : neon_values (k+2) X (Y_2++(n_vst1_f32 (n_vget_low_f32 (neon_block R R_2))))).
  { apply neon_values_append; try assumption; lia. }
  sep_apply (mixed_to_input input_pre (Z.quot batch_pre 4) X ltac:(lia) ltac:(lia)).
  replace output with (output_pre+k*4) by lia.
  sep_apply (merge_output output_pre k 2 Y_2 (n_vst1_f32 (n_vget_low_f32 (neon_block R R_2))) ltac:(lia) ltac:(lia)).
  replace (Z.quot batch_pre 4) with (k+2) by lia.
  Exists (Y_2++(n_vst1_f32 (n_vget_low_f32 (neon_block R R_2)))).
  all: try rewrite FloatArray.undef_full_empty; entailer!; lia.
Qed.
