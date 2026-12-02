Definition rng (m : mem) (lo hi : Z) : mem :=
  fun p => if andb (Z.leb lo p) (Z.ltb p hi) then m p else Noperm.

Definition stt (m : mem) (lo hi : Z) : model :=
  @ConAssertion.mk_Lstate sts (rng m lo hi) Sets.full ∅.

Lemma sepcon_rng : forall (P Q : Assertion) m lo mid hi, lo <= mid -> mid <= hi ->
  P (stt m lo mid) -> Q (stt m mid hi) -> (P ** Q) (stt m lo hi).
Proof.
  intros P Q m lo mid hi H1 H2 HP HQ.
  exists (stt m lo mid), (stt m mid hi).
  split; [ | split; assumption].
  unfold join, ConAssertion.state_join, stt; simpl.
  split; [ | split].
  - intro p. unfold rng.
    destruct (Z.leb_spec lo p), (Z.ltb_spec p mid), (Z.leb_spec mid p), (Z.ltb_spec p hi);
      simpl; try lia; destruct (m p); firstorder (try congruence; eauto).
  - unfold ConAssertion.TokenSet_join. sets_unfold. tauto.
  - unfold ConAssertion.STS_state_join. sets_unfold. tauto.
Qed.


Lemma rng_single : forall M p b, M p = value b -> rng M p (p+1) = single_byte_mem p b.
Proof.
  intros M p b Hp. apply functional_extensionality; intro q. unfold rng, single_byte_mem.
  addr_destruct q p.
  - subst. assert (Z.leb p p = true) by (apply Z.leb_le; lia). assert (Z.ltb p (p+1) = true) by (apply Z.ltb_lt; lia).
    rewrite H, H0. simpl. exact Hp.
  - destruct (Z.leb p q) eqn:E1; destruct (Z.ltb q (p+1)) eqn:E2; simpl; auto;
      apply Z.leb_le in E1; apply Z.ltb_lt in E2; lia.
Qed.

Lemma byte_rng : forall M p q z b, q = p+1 -> M p = value b -> Byte.eqm z b -> store_byte p z (stt M p q).
Proof.
  intros M p q z b Hq Hp Hz. subst q.
  exists b. unfold stt; simpl. repeat split; try (sets_unfold; tauto); auto using rng_single.
Qed.


Lemma four_rng : forall (P1 P2 P3 P4 : Assertion) M x,
  P1 (stt M x (x+1)) -> P2 (stt M (x+1) (x+2)) -> P3 (stt M (x+2) (x+3)) -> P4 (stt M (x+3) (x+4)) ->
  (P1 ** (P2 ** (P3 ** P4))) (stt M x (x+4)).
Proof.
  intros. eapply sepcon_rng with (mid := x+1); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+2); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+3); [lia|lia|assumption|assumption].
Qed.


Lemma emp_stt : forall M p q, q = p -> emp (stt M p q).
Proof.
  intros M p q Hq. subst q. unfold emp, is_unit, ConAssertion.state_empty, stt; simpl.
  repeat split.
  - intro r. unfold rng. destruct (Z.leb p r) eqn:E1; destruct (Z.ltb r p) eqn:E2; simpl; auto.
    apply Z.leb_le in E1; apply Z.ltb_lt in E2; lia.
  - sets_unfold. tauto.
  - sets_unfold. tauto.
Qed.


Lemma store_int_zero : forall M x q, q = x+4 -> isvalidptr_int x ->
  (forall i, 0 <= i < 4 -> M (x+i) = value 0) -> store_int x 0 (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold store_int.
  split.
  - split; [exact Hv | split; vm_compute; discriminate].
  - exists 0, 0, 0, 0. split.
    + vm_compute; reflexivity.
    + pose proof (Hm 0 ltac:(lia)) as H0; rewrite Z.add_0_r in H0.
      pose proof (Hm 1 ltac:(lia)) as H1. pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
      apply four_rng; apply (byte_rng _ _ _ 0 0); try lia; auto; apply Byte.eqm_refl.
Qed.

Lemma store_char_zero : forall M x q, q = x+1 -> isvalidptr_char x -> M x = value 0 -> store_char x 0 (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold store_char.
  split.
  - split; [exact Hv | split; vm_compute; discriminate].
  - apply (byte_rng _ _ _ 0 0); try lia; auto; apply Byte.eqm_refl.
Qed.

Lemma zeros_rec : forall k lo x M, 0 <= x + lo -> x + lo + Z.of_nat k <= addr_max_unsigned ->
  (forall i, 0 <= i < Z.of_nat k -> M (x + lo + i) = value 0) ->
  store_array_rec StoreCharAsElement.storeA x lo (lo + Z.of_nat k) (repeat 0 k) (stt M (x + lo) (x + lo + Z.of_nat k)).
Proof.
  induction k as [|k IH]; intros lo x M H1 H2 Hm.
  - simpl. refine (conj (conj _ _) _); [ change (lo = lo + 0); lia | reflexivity | apply emp_stt; lia ].
  - rewrite Nat2Z.inj_succ in *. simpl repeat. simpl store_array_rec.
    eapply sepcon_rng with (mid := x + lo + 1); [lia|lia| | ].
    + unfold StoreCharAsElement.storeA. replace (sizeof(CHAR)) with 1 by reflexivity. rewrite Z.mul_1_r.
      apply store_char_zero; [lia | split; unfold addr_max_unsigned in *; lia | ].
      pose proof (Hm 0 ltac:(lia)) as H0. rewrite Z.add_0_r in H0. exact H0.
    + replace (lo + Z.succ (Z.of_nat k)) with ((lo + 1) + Z.of_nat k) by lia.
      replace (x + lo + 1) with (x + (lo + 1)) by lia.
      replace (x + lo + Z.succ (Z.of_nat k)) with (x + (lo + 1) + Z.of_nat k) by lia.
      apply IH; [lia | lia | ].
      intros i Hi. replace (x + (lo + 1) + i) with (x + lo + (1 + i)) by lia. apply Hm. lia.
Qed.

Lemma char_full_zero : forall M x n q k, n = Z.of_nat k -> q = x + n -> 0 <= x -> x + n <= addr_max_unsigned ->
  (forall i, 0 <= i < n -> M (x + i) = value 0) -> CharArray.full x n (repeat 0 k) (stt M x q).
Proof.
  intros M x n q k Hn Hq H1 H2 Hm. subst n q. unfold CharArray.full, store_array.
  pose proof (zeros_rec k 0 x M) as Z. rewrite Z.add_0_r in Z. rewrite Z.add_0_l in Z.
  apply Z; try lia. intros i Hi. apply Hm. lia.
Qed.

Lemma al4 : forall p c, p mod 4 = 0 -> c mod 4 = 0 -> (p + c) mod 4 = 0.
Proof. intros p c H H0. rewrite Z.add_mod by lia. rewrite H, H0. reflexivity. Qed.


Lemma store_uchar_zero : forall M x q, q = x+1 -> isvalidptr_char x -> M x = value 0 -> store_uchar x 0 (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold store_uchar.
  split.
  - split; [exact Hv | split; vm_compute; discriminate].
  - apply (byte_rng _ _ _ 0 0); try lia; auto; apply Byte.eqm_refl.
Qed.

Lemma store_uint_zero : forall M x q, q = x+4 -> isvalidptr_int x ->
  (forall i, 0 <= i < 4 -> M (x+i) = value 0) -> store_uint x 0 (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold store_uint.
  split.
  - split; [exact Hv | split; vm_compute; discriminate].
  - exists 0, 0, 0, 0. split.
    + vm_compute; reflexivity.
    + pose proof (Hm 0 ltac:(lia)) as H0; rewrite Z.add_0_r in H0.
      pose proof (Hm 1 ltac:(lia)) as H1. pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
      apply four_rng; apply (byte_rng _ _ _ 0 0); try lia; auto; apply Byte.eqm_refl.
Qed.

Lemma zeros_rec_u : forall k lo x M, 0 <= x + lo -> x + lo + Z.of_nat k <= addr_max_unsigned ->
  (forall i, 0 <= i < Z.of_nat k -> M (x + lo + i) = value 0) ->
  store_array_rec StoreUCharAsElement.storeA x lo (lo + Z.of_nat k) (repeat 0 k) (stt M (x + lo) (x + lo + Z.of_nat k)).
Proof.
  induction k as [|k IH]; intros lo x M H1 H2 Hm.
  - simpl. refine (conj (conj _ _) _); [ change (lo = lo + 0); lia | reflexivity | apply emp_stt; lia ].
  - rewrite Nat2Z.inj_succ in *. simpl repeat. simpl store_array_rec.
    eapply sepcon_rng with (mid := x + lo + 1); [lia|lia| | ].
    + unfold StoreUCharAsElement.storeA. replace (sizeof(UCHAR)) with 1 by reflexivity. rewrite Z.mul_1_r.
      apply store_uchar_zero; [lia | split; unfold addr_max_unsigned in *; lia | ].
      pose proof (Hm 0 ltac:(lia)) as H0. rewrite Z.add_0_r in H0. exact H0.
    + replace (lo + Z.succ (Z.of_nat k)) with ((lo + 1) + Z.of_nat k) by lia.
      replace (x + lo + 1) with (x + (lo + 1)) by lia.
      replace (x + lo + Z.succ (Z.of_nat k)) with (x + (lo + 1) + Z.of_nat k) by lia.
      apply IH; [lia | lia | ].
      intros i Hi. replace (x + (lo + 1) + i) with (x + lo + (1 + i)) by lia. apply Hm. lia.
Qed.

Lemma uchar_full_zero : forall M x n q k, n = Z.of_nat k -> q = x + n -> 0 <= x -> x + n <= addr_max_unsigned ->
  (forall i, 0 <= i < n -> M (x + i) = value 0) -> UCharArray.full x n (repeat 0 k) (stt M x q).
Proof.
  intros M x n q k Hn Hq H1 H2 Hm. subst n q. unfold UCharArray.full, store_array.
  pose proof (zeros_rec_u k 0 x M) as Z. rewrite Z.add_0_r in Z. rewrite Z.add_0_l in Z.
  apply Z; try lia. intros i Hi. apply Hm. lia.
Qed.

Definition M0 : mem := fun _ => value 0.
