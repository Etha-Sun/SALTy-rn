(* Non-emptiness witness for spec.c::equivalent's Require (E2-15 x24-transposec).
   The statement `equivalent_pre_satisfiable` is NOT written here: proof/check.py generates it from the QCP goal
   `equivalent_partial_solve_wit_1_pure` of the equivalence unit (the Require of spec.c::equivalent: pure hypotheses and the heap
   atoms, the cells of the function's own parameters dropped) and prepends it.
   Concrete instance: block_width = block_height = 4, input_stride = output_stride = 12 (3*4 <= 12); the input window is the over-read window
   nin16 = (4-1)*12 + xt_last24(4) = 52 bytes at [16,68), output_a [68,116), output_b [116,164) (nout = (4-1)*12 + 3*4 = 48); every byte holds 0.
   vf is the greedy vsetvl: vf a = min a N (it satisfies the three-section model of RVV 1.0 for every N > 0).  Memory model: a byte holds the value 0. *)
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

Require Import Coq.Logic.FunctionalExtensionality.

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

Lemma noninit_rng : forall M p q b, q = p+1 -> M p = value b -> store_byte_noninit p (stt M p q).
Proof.
  intros M p q b Hq Hp. subst q.
  unfold store_byte_noninit, CRules.mstore_noninit. unfold stt; simpl.
  split; [sets_unfold; tauto | split; [sets_unfold; tauto | right]].
  exists b. apply rng_single; exact Hp.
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

Definition M0 : Z -> mem_var := fun p => value 0.

Lemma valid_char : forall x, 0 <= x -> x <= 1000000 -> isvalidptr_char x.
Proof.
  intros x H1 H2. unfold isvalidptr_char.
  assert (addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity). lia.
Qed.

Lemma uchar_zero : forall x q, q = x + 1 -> 0 <= x -> x <= 1000000 -> store_uchar x 0 (stt M0 x q).
Proof.
  intros x q Hq H1 H2. unfold store_uchar.
  split.
  - split; [apply valid_char; lia | ]. split; [lia | vm_compute; discriminate].
  - apply (byte_rng M0 x q 0 0); [exact Hq | reflexivity | apply Byte.eqm_refl].
Qed.

Lemma uchar_undef : forall x q, q = x + 1 -> 0 <= x -> x <= 1000000 -> undef_store_uchar x (stt M0 x q).
Proof.
  intros x q Hq H1 H2. unfold undef_store_uchar.
  split.
  - apply valid_char; lia.
  - apply (noninit_rng M0 x q 0); [exact Hq | reflexivity].
Qed.

Lemma sizeof_uchar_one : sizeof(UCHAR) = 1.
Proof. vm_compute; reflexivity. Qed.

Lemma uel : forall x lo q, q = x + lo + 1 -> 0 <= x + lo -> x + lo <= 1000000 ->
  StoreUCharAsElement.storeA x lo 0 (stt M0 (x + lo) q).
Proof.
  intros x lo q Hq H1 H2. unfold StoreUCharAsElement.storeA.
  rewrite sizeof_uchar_one. replace (x + lo * 1) with (x + lo) by lia.
  apply uchar_zero; lia.
Qed.

Lemma uel_undef : forall x lo q, q = x + lo + 1 -> 0 <= x + lo -> x + lo <= 1000000 ->
  StoreUCharAsElement.undefstoreA x lo (stt M0 (x + lo) q).
Proof.
  intros x lo q Hq H1 H2. unfold StoreUCharAsElement.undefstoreA.
  rewrite sizeof_uchar_one. replace (x + lo * 1) with (x + lo) by lia.
  apply uchar_undef; lia.
Qed.

Lemma uarr : forall n x lo, 0 <= x + lo -> x + (lo + Z.of_nat n) <= 1000000 ->
  store_array_rec StoreUCharAsElement.storeA x lo (lo + Z.of_nat n) (repeat 0 n) (stt M0 (x + lo) (x + (lo + Z.of_nat n))).
Proof.
  induction n; intros x lo H1 H2.
  - simpl. refine (conj (conj _ _) _); [ change (lo = lo + 0); lia | reflexivity | apply emp_stt; lia ].
  - rewrite Nat2Z.inj_succ in *. simpl.
    eapply sepcon_rng with (mid := x + lo + 1); [lia | lia | | ].
    + apply uel; lia.
    + replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
      replace (x + lo + 1) with (x + (lo + 1)) by lia.
      apply IHn; lia.
Qed.

Lemma uarr_undef : forall n x lo, 0 <= x + lo -> x + (lo + Z.of_nat n) <= 1000000 ->
  store_undef_array_rec StoreUCharAsElement.undefstoreA x lo (lo + Z.of_nat n) n (stt M0 (x + lo) (x + (lo + Z.of_nat n))).
Proof.
  induction n; intros x lo H1 H2.
  - simpl. refine (conj _ _); [ change (lo = lo + 0); lia | apply emp_stt; lia ].
  - rewrite Nat2Z.inj_succ in *. simpl.
    eapply sepcon_rng with (mid := x + lo + 1); [lia | lia | | ].
    + apply uel_undef; lia.
    + replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
      replace (x + lo + 1) with (x + (lo + 1)) by lia.
      apply IHn; lia.
Qed.

Lemma uchars_zero : forall n x, 0 <= x -> x + Z.of_nat n <= 1000000 ->
  UCharArray.full x (Z.of_nat n) (repeat 0 n) (stt M0 x (x + Z.of_nat n)).
Proof.
  intros n x H1 H2. unfold UCharArray.full, store_array.
  pose proof (uarr n x 0 ltac:(lia) ltac:(lia)) as H.
  replace (x + 0) with x in H by lia. replace (0 + Z.of_nat n) with (Z.of_nat n) in H by lia. exact H.
Qed.

Lemma uchars_undef : forall n x, 0 <= x -> x + Z.of_nat n <= 1000000 ->
  UCharArray.undef_full x (Z.of_nat n) (stt M0 x (x + Z.of_nat n)).
Proof.
  intros n x H1 H2. unfold UCharArray.undef_full, store_undef_array.
  rewrite Nat2Z.id.
  pose proof (uarr_undef n x 0 ltac:(lia) ltac:(lia)) as H.
  replace (x + 0) with x in H by lia. replace (0 + Z.of_nat n) with (Z.of_nat n) in H by lia. exact H.
Qed.

Lemma vsl_ok_min : forall N, 0 < N -> vsl_ok N (fun a => if Z.leb a N then a else N).
Proof.
  intros N HN a Ha. unfold vsetvl_rel.
  destruct (Z.leb_spec a N); [left; lia | ].
  destruct (Z.lt_ge_cases a (2 * N)); [right; left; lia | right; right; lia].
Qed.

Lemma spatial_ok : (UCharArray.full 16 52 (repeat 0 52) **
  UCharArray.full 68 48 (repeat 0 48) **
  UCharArray.full 116 48 (repeat 0 48)) (stt M0 16 164).
Proof.
  eapply sepcon_rng with (mid := 116); [lia | lia | | ].
  - eapply sepcon_rng with (mid := 68); [lia | lia | | ].
    + exact (uchars_zero 52 16 ltac:(lia) ltac:(lia)).
    + exact (uchars_zero 48 68 ltac:(lia) ltac:(lia)).
  - exact (uchars_zero 48 116 ltac:(lia) ltac:(lia)).
Qed.

Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
  exists 4, 4, 12, 12, 116, 68, 16, (fun a => if Z.leb a XT_NVAL then a else XT_NVAL), 116, 68, 16, 12, 12, 4, 4,
    (repeat 0 48), (repeat 0 48), (repeat 0 52), (stt M0 16 164).
  assert (Hmax : UINT64_MAX = 18446744073709551615) by (vm_compute; reflexivity).
  assert (Hmax2 : INT64_MAX = 9223372036854775807) by (vm_compute; reflexivity).
  repeat split; try (rewrite Hmax); try (rewrite Hmax2); try discriminate; try (vm_compute; reflexivity); try lia.
  - apply vsl_ok_min; vm_compute; reflexivity.
  - exact spatial_ok.
Qed.
