  unfold @W@; intros; repeat rewrite sizeof_float in *.
  all: first [ (exfalso; subst batch; simpl in *; lia) | (entailer!; try lia; try reflexivity) ].
