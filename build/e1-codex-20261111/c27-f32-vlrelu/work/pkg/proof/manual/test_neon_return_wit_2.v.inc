Proof.
  unfold test_neon_return_wit_2. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (EB : batch = 4).
  { destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
      subst batch; try reflexivity;
      repeat match goal with
      | H : Z.land _ _ = _ |- _ => vm_compute in H
      | H : Z.land _ _ <> _ |- _ => vm_compute in H
      end; lia. }
  subst batch. replace (4 ÷ 4) with 1 in * by reflexivity.
  match goal with H : lrelu_ok _ c X |- _ => pose proof H as Hok end.
  assert (HXlen : Zlength X = batch_pre ÷ 4) by exact (proj1 Hok).
  assert (HL : n_vld1q_f32_mix_rel k (some_pre X 3) R).
  { replace k with (batch_pre ÷ 4 - 1) by lia. assumption. }
  assert (HM : n_vmulq_f32_rel R (n_vdupq_n_f32 c) R_2) by assumption.
  fold (neon_loaded_bits c R R_2).
  rewrite neon_store_low1.
  rewrite (neon_loaded_prefix (batch_pre ÷ 4) X k 1 c R R_2 ltac:(lia) ltac:(lia) ltac:(lia) Hok HL HM).
  sep_apply (mixed_to_input input_pre (batch_pre ÷ 4) X ltac:(lia) HXlen).
  subst output.
  sep_apply (merge_lrelu_blocks output_pre c X k 1 ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (k+1) with (batch_pre ÷ 4) by lia.
  rewrite ?FloatArray.undef_full_empty. entailer!.
Qed.
