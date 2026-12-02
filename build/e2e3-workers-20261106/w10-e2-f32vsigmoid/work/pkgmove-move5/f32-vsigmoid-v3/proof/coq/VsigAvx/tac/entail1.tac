  unfold @W@; right; intros.
  rewrite real_cutoff, real_one, real_c1, real_c2, real_c3, real_c4, real_c5, real_ln2_lo, real_ln2_hi, real_log2e, real_magic, real_sign.
  pose proof (Zlength_nonneg A) as HA0.
  assert (Hs : Z.shiftr batch_pre 2 - Z.shiftr batch_pre 2 = 0) by lia.
  rewrite Hs.
  entailer!.
  all: try (symmetry; apply sublist_self; lia).
  all: exact (shr2_exact _ PreH7).
