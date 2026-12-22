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
  match goal with H : lrelu_related _ _ _ _ |- _ => pose proof H as Hrel0 end.
  match goal with H : Zlength X = _ |- _ => pose proof H as HXlen end.
  assert (HL : n_vld1q_f32_mix_rel k (some_pre X 3) R).
  { replace k with (batch_pre ÷ 4 - 3) by lia. assumption. }
  assert (HM : n_vmulq_f32_rel R (n_vdupq_n_f32 c) R_2) by assumption.
  fold (neon_loaded_bits c R R_2).
  sep_apply (merge_output output 2 1
    (n_vst1_f32 (n_vget_low_f32 (neon_loaded_bits c R R_2)))
    (n_vst1_lane_f32 (n_vget_high_f32 (neon_loaded_bits c R R_2)) 0) ltac:(lia) ltac:(lia)).
  rewrite neon_store_three_out.
  pose proof (neon_loaded_related_ext (batch_pre ÷ 4) X k 3 c R R_2 L_2 ltac:(lia) ltac:(lia) ltac:(lia) HXlen Hrel0 HL HM) as Hrel.
  sep_apply (mixed_to_input input_pre (batch_pre ÷ 4) X ltac:(lia) HXlen).
  subst output.
  pose proof (merge_output output_pre k 3 L_2 (neon_out 3 c R R_2) ltac:(lia) ltac:(lia)) as Hm.
  assert (Hrel' : lrelu_related (batch_pre ÷ 4) c X (L_2 ++ neon_out 3 c R R_2)).
  { replace (batch_pre ÷ 4) with (k+3) by lia. exact Hrel. }
  replace (k+3) with (batch_pre ÷ 4) in Hm by lia.
  replace (2+1) with 3 by reflexivity.
  replace (3-2-1) with 0 by lia.
  rewrite FloatArray.undef_full_empty.
  sep_apply Hm.
  Exists (L_2 ++ neon_out 3 c R R_2).
  rewrite ?FloatArray.undef_full_empty. entailer!.
Qed.
