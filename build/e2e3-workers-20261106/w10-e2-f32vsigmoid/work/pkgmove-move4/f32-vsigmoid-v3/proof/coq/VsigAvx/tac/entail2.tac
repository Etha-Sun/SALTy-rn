  unfold @W@; right; intros.
  repeat rewrite sizeof_float in *.
  pose proof (Zlength_nonneg A) as HA0.
  assert (E2 : Z.shiftr (batch - 16 * 4) 2 = r_2 - 16).
  { pose proof PreH7 as H5. rewrite Z.shiftr_div_pow2 in H5 by lia. rewrite Z.shiftr_div_pow2 by lia.
    change (2 ^ 2) with 4 in *. Z.to_euclidean_division_equations. lia. }
  assert (E1 : Z.shiftr batch_pre 2 - (r_2 - 16) = k_2 + 16) by lia.
  rewrite E2. rewrite E1. rewrite <- PreH7.
  entailer!.
  all: chunkrw.
  all: (sep_apply (loop_step16 A (Z.shiftr batch_pre 2) k_2 r_2 input_pre output_pre input output ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); cancel).
