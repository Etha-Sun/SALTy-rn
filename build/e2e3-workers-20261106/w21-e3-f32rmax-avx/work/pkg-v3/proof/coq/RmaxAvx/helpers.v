Lemma kdr : forall b, 0 <= b -> Z.rem b 4 = 0 -> b = 4 * (b / 4).
Proof. intros b Hb H. rewrite Z.rem_mod_nonneg in H by lia. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.
Lemma kdm : forall b, b mod 4 = 0 -> b = 4 * (b / 4).
Proof. intros b H. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.
Ltac ksh := repeat rewrite Z.shiftr_div_pow2 in * by lia; try (change (2 ^ 2) with 4 in *); repeat (match goal with H : ?b mod 4 = 0 |- _ => let H' := fresh "Hdm" in pose proof (kdm b H) as H'; clear H | H : Z.rem ?b 4 = 0 |- _ => let H' := fresh "Hdm" in pose proof (kdr b ltac:(lia) H) as H'; clear H end).
Ltac ksub := repeat match goal with H : ?v = Z.shiftr _ 2 |- _ => is_var v; subst v end.
Ltac kred := try (cbv [Z.land Pos.land] in *).
Ltac kdiv1 e :=
  let H1 := fresh "Hdv" in let H2 := fresh "Hbd" in let q := fresh "q" in let r := fresh "r" in let E1 := fresh "E" in let E2 := fresh "E" in
  pose proof (Z.div_mod e 4 ltac:(lia)) as H1; pose proof (Z.mod_pos_bound e 4 ltac:(lia)) as H2;
  remember (Z.div e 4) as q eqn:E1 in *; remember (Z.modulo e 4) as r eqn:E2 in *; clear E1 E2.
Ltac kdiv := repeat match goal with
  | |- context[Z.div ?e 4] => kdiv1 e
  | H : context[Z.div ?e 4] |- _ => kdiv1 e
  end.
Ltac kundef := repeat match goal with
  | |- ?L |-- ?R =>
      match L with context[UIntArray.full ?p ?n ?l] =>
        match R with context[UIntArray.undef_full p n] => sep_apply (UIntArray.full_to_undef_full p n l) end end
  end.
Ltac klia := repeat rewrite sizeof_float in *; repeat rewrite Z.shiftr_div_pow2 in * by lia; try (change (2 ^ 2) with 4 in *); Z.to_euclidean_division_equations; lia.

Lemma kok_X : forall (X : list fp32) n m, Zlength X = n -> m <= n -> no_nan_list X n -> forall i, 0 <= i < m -> ok (Znth i (bitsl X) 0).
Proof. intros. eapply ok_bitsl; eauto. Qed.

Lemma kstep : forall (X : list fp32) Init n pos m off V, Zlength X = n -> 0 < m -> 0 <= off -> off + 8 <= m -> pos + m <= n ->
  no_nan_list X n -> no_nan Init -> lane_inv8 (bits32 Init) (bitsl X) pos m off V ->
  lane_inv8 (bits32 Init) (bitsl X) (pos + m) m off (avx_max256_list V (avx_loadu_ps_list X (pos + off))).
Proof.
  intros X Init n pos m off V HL Hm Ho Hom Hl HX HI HV.
  apply (lane_step m (bits32 Init) X pos off V Hm Ho Hom).
  - rewrite HL. exact Hl.
  - exact (kok_X X n (pos + m) HL Hl HX).
  - exact (ok_init _ HI).
  - exact HV.
Qed.

Lemma kmod_intro : forall a N k, 0 < N -> a = N * k -> a mod N = 0.
Proof. intros a N k HN E. rewrite E, Z.mul_comm. apply Z.mod_mul. lia. Qed.

Lemma kfa_step : forall base input k n (L : list fp32), 0 <= k -> k + 1 <= n -> Zlength L = n -> input = base + k * 4 ->
  FloatArray.full input (n - k) (sublist k n L) ** FloatArray.full base k (sublist 0 k L)
  |-- FloatArray.full base (k + 1) (sublist 0 (k + 1) L) ** FloatArray.full (input + 1 * 4) (n - (k + 1)) (sublist (k + 1) n L).
Proof.
  intros base input k n L Hk Hkn HL Hin.
  pose proof (FloatArray.full_split_to_full input 1 (n - k) (sublist k n L) ltac:(lia)) as S.
  sep_apply S.
  assert (E1 : sublist 0 1 (sublist k n L) = sublist k (k + 1) L).
  { rewrite (Zsublist_Zsublist 1 n 0 k L) by lia. f_equal; lia. }
  assert (E2 : sublist 1 (n - k) (sublist k n L) = sublist (k + 1) n L).
  { rewrite (Zsublist_Zsublist (n - k) n 1 k L) by lia. f_equal; lia. }
  rewrite E1, E2.
  assert (Em : input = base + k * 4) by exact Hin.
  assert (Eap : sublist 0 (k + 1) L = sublist 0 k L ++ sublist k (k + 1) L).
  { apply (sublist_split 0 (k + 1) k L); lia. }
  rewrite Eap.
  assert (Ec : FloatArray.full base k (sublist 0 k L) ** FloatArray.full input 1 (sublist k (k + 1) L)
               |-- FloatArray.full base (k + 1) (sublist 0 k L ++ sublist k (k + 1) L)).
  { replace input with (base + k * 4) by (symmetry; exact Hin).
    pose proof (FloatArray.full_merge_to_full base k (k + 1) (sublist 0 k L) (sublist k (k + 1) L)) as M.
    replace (k + 1 - k) with 1 in M by lia.
    assert (Esz : sizeof_front_end_type FET_float = 4) by (rewrite sizeof_float; reflexivity).
    unfold FloatArray.full in *. exact (M ltac:(lia)). }
  replace (n - k - 1) with (n - (k + 1)) by lia.
  sep_apply Ec. entailer!.
Qed.

Lemma kfa_join : forall base input k n (L : list fp32), 0 <= k -> k <= n -> Zlength L = n -> input = base + k * 4 ->
  FloatArray.full base k (sublist 0 k L) ** FloatArray.full input (n - k) (sublist k n L) |-- FloatArray.full base n L.
Proof.
  intros base input k n L Hk Hkn HL Hin.
  pose proof (FloatArray.full_merge_to_full base k n (sublist 0 k L) (sublist k n L)) as M.
  assert (Eap : sublist 0 k L ++ sublist k n L = L).
  { rewrite <- (sublist_split 0 n k L) by lia. rewrite <- HL. apply sublist_self; lia. }
  rewrite Eap in M. subst input. exact (M ltac:(lia)).
Qed.
Ltac kland := idtac.
