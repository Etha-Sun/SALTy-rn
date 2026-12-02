Proof.
  unfold test_neon_entail_wit_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  pose proof (Z.quot_rem batch 4 ltac:(lia)) as Hqr.
  assert (Hq : Z.quot (batch-16) 4 = Z.quot batch 4-4).
  { symmetry. apply Z.quot_unique with (r:=0); lia. }
  pose proof (Z.quot_rem (batch-16) 4 ltac:(lia)) as Hqrs.
  assert (Hr : Z.rem (batch-16) 4=0) by lia.
  fold magic_vector in *.
  fold (neon_block R R_2).
  assert (HB : neon_chunk k_2 4 X (n_vst1q_f32 (neon_block R R_2))).
  { apply neon_block_chunk with (n:=3); try assumption; try lia.
    replace k_2 with (Z.quot batch_pre 4-Z.quot batch 4) by lia. exact PreH3. }
  assert (HV : neon_values (k_2+4) X (Y_2++n_vst1q_f32 (neon_block R R_2))).
  { apply neon_values_append; try assumption; lia. }
  replace output with (output_pre+k_2*4) by lia.
  sep_apply (merge_output output_pre k_2 4 Y_2 (n_vst1q_f32 (neon_block R R_2)) ltac:(lia) ltac:(lia)).
  Exists (Y_2++n_vst1q_f32 (neon_block R R_2)) (k_2+4).
  all: entailer!; replace (4*4) with 16 in * by lia; rewrite ?Hq; entailer!; lia.
Qed.
