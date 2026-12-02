
Ltac wsolve :=
  first
  [ (refine (uchar_full_zero _ _ _ _ 16 _ _ _ _ _); [ reflexivity | lia | lia | lia | intros; reflexivity ])
  | (apply UCharArray.full_to_undef_full with (l := repeat 0 1); refine (uchar_full_zero _ _ _ _ 1 _ _ _ _ _); [ reflexivity | lia | lia | lia | intros; reflexivity ])
  | (eapply store_uint_zero; [ lia | (unfold isvalidptr_int, aligned_4; repeat split; first [ (apply al4; [ assumption | reflexivity ]) | lia ]) | intros; reflexivity ]) ].

Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
  intros p Hp4 Hp64 Hp32 Hlay.
  destruct Hlay as (L0 & L1).
  rewrite Z.add_0_r in L0.
  exists (p-1), (p-2), (p-18), 1, 0, 0, (repeat 0 16), (stt M0 (p-18) (p+8)).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
  1-9: first [ (unfold INT_MIN, INT_MAX, INT64_MAX; simpl; lia) | lia | (vm_compute; reflexivity) ].
  rewrite L0, L1.
  assert (HAM : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity).
  eapply sepcon_rng with (mid := p+4); [lia|lia| | wsolve ].
  eapply sepcon_rng with (mid := p); [lia|lia| | wsolve ].
  eapply sepcon_rng with (mid := p-1); [lia|lia| | wsolve ].
  eapply sepcon_rng with (mid := p-2); [lia|lia| | wsolve ].
  wsolve.
Qed.
