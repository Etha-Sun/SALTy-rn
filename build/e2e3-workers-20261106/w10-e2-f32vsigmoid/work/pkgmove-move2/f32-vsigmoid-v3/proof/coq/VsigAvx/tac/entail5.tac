  unfold @W@; intros.
  repeat rewrite sizeof_float in *.
  pose proof (Zlength_nonneg A) as HA0.
  assert (Hr : r_3 = 7 \/ r_3 = 6 \/ r_3 = 5 \/ r_3 = 4 \/ r_3 = 3 \/ r_3 = 2 \/ r_3 = 1 \/ r_3 = 0) by lia.
  assert (Hb : batch = 4 * r_3) by lia.
  destruct Hr as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in Hb; subst batch.
  - rewrite E in *; subst k_3; Left; Left; Left; Left; Left; Left; Left; Exists (Z.shiftr batch_pre 2 - 7) 7; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Left; Left; Left; Left; Left; Right; Exists (Z.shiftr batch_pre 2 - 6) 6; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Left; Left; Left; Left; Right; Exists (Z.shiftr batch_pre 2 - 5) 5; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Left; Left; Left; Right; Exists (Z.shiftr batch_pre 2 - 4) 4; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Left; Left; Right; Exists (Z.shiftr batch_pre 2 - 3) 3; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Left; Right; Exists (Z.shiftr batch_pre 2 - 2) 2; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Left; Right; Exists (Z.shiftr batch_pre 2 - 1) 1; entailer!; try lia; try reflexivity; try cancel.
  - rewrite E in *; subst k_3; Right; Exists (Z.shiftr batch_pre 2 - 0) 0; entailer!; try lia; try reflexivity; try cancel.
