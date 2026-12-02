Proof.
  unfold test_neon_return_wit_1. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (EB : batch = 12).
  { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
      subst batch; try reflexivity;
      repeat match goal with
      | H : Z.land _ _ = _ |- _ => vm_compute in H
      | H : Z.land _ _ <> _ |- _ => vm_compute in H
      end; lia. }
  subst batch. replace (12 ÷ 4) with 3 in * by reflexivity.
  match goal with H : lrelu_ok _ c X |- _ => pose proof H as Hok end.
  assert (HXlen : Zlength X = batch_pre ÷ 4) by exact (proj1 Hok).
  assert (HL : n_vld1q_f32_mix_rel k (some_pre X 3) R).
  { replace k with (batch_pre ÷ 4 - 3) by lia. assumption. }
  assert (HM : n_vmulq_f32_rel R (n_vdupq_n_f32 c) R_2) by assumption.
  fold (neon_loaded_bits c R R_2).
  sep_apply (merge_output output 2 1
    (n_vst1_f32 (n_vget_low_f32 (neon_loaded_bits c R R_2)))
    (n_vst1_lane_f32 (n_vget_high_f32 (neon_loaded_bits c R R_2)) 0) ltac:(lia) ltac:(lia)).
  rewrite neon_store_three.
  rewrite (neon_loaded_prefix (batch_pre ÷ 4) X k 3 c R R_2 ltac:(lia) ltac:(lia) ltac:(lia) Hok HL HM).
  sep_apply (mixed_to_input input_pre (batch_pre ÷ 4) X ltac:(lia) HXlen).
  subst output.
  replace (2+1) with 3 by reflexivity.
  replace (3-2-1) with 0 by lia.
  rewrite FloatArray.undef_full_empty.
  sep_apply (merge_lrelu_blocks output_pre c X k 3 ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (k+3) with (batch_pre ÷ 4) by lia.
  rewrite ?FloatArray.undef_full_empty. entailer!.
Qed.
