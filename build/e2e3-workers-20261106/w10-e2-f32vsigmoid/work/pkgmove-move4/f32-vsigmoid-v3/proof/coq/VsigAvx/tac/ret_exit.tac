  unfold @W@; left; intros.
  repeat rewrite sizeof_float in *.
  pose proof (Zlength_nonneg A) as HA0.
  assert (Hk : k = Z.shiftr batch_pre 2) by lia.
  rewrite Hk.
  assert (SS : sublist 0 (Z.shiftr batch_pre 2) A = A) by (apply sublist_self; lia).
  rewrite SS.
  entailer!.
