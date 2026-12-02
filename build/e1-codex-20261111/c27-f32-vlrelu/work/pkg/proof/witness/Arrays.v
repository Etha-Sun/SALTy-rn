(* Generic arrays at an aligned base: FloatArray.full / undef_full / IntArray.full holding in a memory state `stt M x q`. *)

Lemma float_full : forall n F x M q, n = Zlength F -> q = x + 4 * n -> 0 <= x -> x mod 4 = 0 -> x + 4 * n <= addr_max_unsigned ->
  Forall (fun f => 0 <= bits_of_fp32 f <= 4294967295) F ->
  (forall p, x <= p < x + 4 * n -> M p = mem_of F x p) -> FloatArray.full x n F (stt M x q).
Proof.
  intros n F x M q Hn Hq H0 H4 Hmax Hb Hm. subst n q.
  pose proof (mem_of_cells F x H0 H4 Hmax Hb) as Hc.
  assert (Hc2 : cells M x F).
  { eapply cells_range; [ | exact Hc]. intros p Hp. symmetry. apply Hm. exact Hp. }
  unfold FloatArray.full, store_array.
  pose proof (cells_store F M x 0 (Zlength F)) as G.
  replace (x + 0 * 4) with x in G by lia.
  apply G; [lia | exact Hc2].
Qed.

Lemma undef_full_of : forall n x M q, 0 <= n -> q = x + 4 * n -> 0 <= x -> x mod 4 = 0 -> x + 4 * n <= addr_max_unsigned ->
  (forall p, x <= p < x + 4 * n -> M p = Noninit) -> FloatArray.undef_full x n (stt M x q).
Proof.
  intros n x M q Hn Hq H0 H4 Hmax Hm. subst q.
  unfold FloatArray.undef_full, store_undef_array.
  pose proof (undef_cells (Z.to_nat n) M x 0 n) as G.
  rewrite Z2Nat.id in G by exact Hn.
  replace (x + 0 * 4) with x in G by lia.
  replace (x + (0 + n) * 4) with (x + 4 * n) in G by lia.
  apply G; [lia | exact H4 | exact H0 | lia | ].
  intros p Hp. apply Hm. lia.
Qed.

Lemma icells_range2 : forall T M M' x, (forall p, x <= p < x + 4 * Zlength T -> M p = M' p) -> icells M x T -> icells M' x T.
Proof.
  induction T as [ | f l IH]; intros M M' x Hmm Hc; cbn [icells] in Hc |- *; [exact I | ].
  rewrite Zlength_cons in Hmm. pose proof (Zlength_nonneg l).
  destruct Hc as [(Hv & Hb & Hm) Hl]. split.
  - split; [exact Hv | split; [exact Hb | ]]. intros i Hi. rewrite <- Hmm by lia. apply Hm; lia.
  - eapply IH; [ | exact Hl]. intros p Hp. apply Hmm. lia.
Qed.

Lemma int_full : forall n T x M q, n = Zlength T -> q = x + 4 * n -> 0 <= x -> x mod 4 = 0 -> x + 4 * n <= addr_max_unsigned ->
  Forall (fun v => Int.min_signed <= v <= Int.max_signed) T ->
  (forall p, x <= p < x + 4 * n -> M p = imem T x p) -> IntArray.full x n T (stt M x q).
Proof.
  intros n T x M q Hn Hq H0 H4 Hmax Hb Hm. subst n q.
  pose proof (imem_icells T x H0 H4 Hmax Hb) as Hc.
  assert (Hc2 : icells M x T).
  { eapply icells_range2; [ | exact Hc]. intros p Hp. symmetry. apply Hm. exact Hp. }
  unfold IntArray.full, store_array.
  pose proof (icells_store T M x 0 (Zlength T)) as G.
  replace (x + 0 * 4) with x in G by lia.
  apply G; [lia | exact Hc2].
Qed.
