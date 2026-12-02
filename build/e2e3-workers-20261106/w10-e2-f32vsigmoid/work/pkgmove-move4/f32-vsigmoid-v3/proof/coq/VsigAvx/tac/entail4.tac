  unfold @W@; right; intros.
  repeat rewrite sizeof_float in *.
  pose proof (Zlength_nonneg A) as HA0.
  assert (E2 : Z.shiftr (batch_2 - 8 * 4) 2 = r_3 - 8).
  { pose proof PreH5 as H5. rewrite Z.shiftr_div_pow2 in H5 by lia. rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 2) with 4 in *. Z.to_euclidean_division_equations. lia. }
  assert (E1 : Z.shiftr batch_pre 2 - (r_3 - 8) = k_3 + 8) by lia.
  rewrite E2. rewrite E1. rewrite <- PreH5.
  entailer!.
  all: chunkrw.
  all: (sep_apply (loop_step A (Z.shiftr batch_pre 2) k_3 r_3 input_pre output_pre input_2 output_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); cancel).
