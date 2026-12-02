(* Non-emptiness witness for spec.c::equivalent's Require.
   The statement `equivalent_pre_satisfiable` is NOT written here: proof/check.py generates it from the QCP goal
   `equivalent_partial_solve_wit_1_pure` (the Require of spec.c::equivalent: pure hypotheses and the heap atoms, the cells of the
   function's own parameters dropped) and prepends it.
   Concrete instance: kernel_elements = channels = N = 1, Off = [0], X = I = Out = [0], fill = 0;
   tab_a at 96 (8 bytes, holds y_a = 120), tab_b at 104 (holds y_b = 124), input at 112, index at 116, y_a at 120, y_b at 124
   (consecutive regions of one memory). vf a := min a VLANES (an instance of the vsetvl model). *)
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

Lemma emp_stt : forall M p q, q = p -> emp (stt M p q).
Proof.
  intros M p q Hq. subst q. unfold emp, is_unit, ConAssertion.state_empty, stt; simpl.
  repeat split.
  - intro r. unfold rng. destruct (Z.leb p r) eqn:E1; destruct (Z.ltb r p) eqn:E2; simpl; auto.
    apply Z.leb_le in E1; apply Z.ltb_lt in E2; lia.
  - sets_unfold. tauto.
  - sets_unfold. tauto.
Qed.

(* the memory: every byte is 0 except the first byte of the two pointer cells *)
Definition bval (p : Z) : Z := if Z.eqb p 96 then 120 else if Z.eqb p 104 then 124 else 0.
Definition Mw : Z -> mem_var := fun p => value (bval p).

Lemma Mw_at : forall p b, bval p = b -> Mw p = value b.
Proof. intros p b H. unfold Mw. rewrite H. reflexivity. Qed.

Lemma byte_at : forall x p q z, x = p -> q = p + 1 -> bval p = z -> store_byte x z (stt Mw p q).
Proof.
  intros x p q z Hx Hq Hz. subst x.
  apply (byte_rng Mw p q z z Hq); [apply Mw_at; exact Hz | apply Byte.eqm_refl].
Qed.

Lemma bytes4 : forall x v z1 z2 z3 z4, merge_int z1 z2 z3 z4 v ->
  bval x = z1 -> bval (x+1) = z2 -> bval (x+2) = z3 -> bval (x+3) = z4 -> store_4byte x v (stt Mw x (x+4)).
Proof.
  intros x v z1 z2 z3 z4 Hm H1 H2 H3 H4.
  exists z1, z2, z3, z4. split; [exact Hm | ].
  eapply sepcon_rng with (mid := x+1); [lia | lia | | ].
  - apply byte_at; lia || assumption.
  - eapply sepcon_rng with (mid := x+2); [lia | lia | | ].
    + apply byte_at; lia || assumption.
    + eapply sepcon_rng with (mid := x+3); [lia | lia | | ].
      * apply byte_at; lia || assumption.
      * apply byte_at; lia || assumption.
Qed.

Lemma bytes8 : forall x v z1 z2 z3 z4 z5 z6 z7 z8, merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v ->
  bval x = z1 -> bval (x+1) = z2 -> bval (x+2) = z3 -> bval (x+3) = z4 -> bval (x+4) = z5 -> bval (x+5) = z6 -> bval (x+6) = z7 -> bval (x+7) = z8 ->
  store_8byte x v (stt Mw x (x+8)).
Proof.
  intros x v z1 z2 z3 z4 z5 z6 z7 z8 Hm H1 H2 H3 H4 H5 H6 H7 H8.
  exists z1, z2, z3, z4, z5, z6, z7, z8. split; [exact Hm | ].
  eapply sepcon_rng with (mid := x+1); [lia | lia | | ].
  - apply byte_at; lia || assumption.
  - eapply sepcon_rng with (mid := x+2); [lia | lia | | ].
    + apply byte_at; lia || assumption.
    + eapply sepcon_rng with (mid := x+3); [lia | lia | | ].
      * apply byte_at; lia || assumption.
      * eapply sepcon_rng with (mid := x+4); [lia | lia | | ].
        -- apply byte_at; lia || assumption.
        -- eapply sepcon_rng with (mid := x+5); [lia | lia | | ].
           ++ apply byte_at; lia || assumption.
           ++ eapply sepcon_rng with (mid := x+6); [lia | lia | | ].
              ** apply byte_at; lia || assumption.
              ** eapply sepcon_rng with (mid := x+7); [lia | lia | | ].
                 --- apply byte_at; lia || assumption.
                 --- apply byte_at; lia || assumption.
Qed.

Lemma valid_int_aux : forall x, 0 <= x -> x <= 1000000 -> x mod 4 = 0 -> isvalidptr_int x.
Proof.
  intros x H1 H2 H3. unfold isvalidptr_int, aligned_4.
  assert (Hmax : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity).
  rewrite Hmax. lia.
Qed.

Lemma uint_cell0 : forall x q, q = x + 4 -> 0 <= x -> x <= 1000000 -> x mod 4 = 0 ->
  bval x = 0 -> bval (x+1) = 0 -> bval (x+2) = 0 -> bval (x+3) = 0 -> store_uint x 0 (stt Mw x q).
Proof.
  intros x q Hq H1 H2 H3 B1 B2 B3 B4. subst q. unfold store_uint.
  split.
  - split; [apply valid_int_aux; assumption | ]. split; [lia | vm_compute; discriminate].
  - apply (bytes4 x 0 0 0 0 0); [vm_compute; reflexivity | assumption | assumption | assumption | assumption].
Qed.

Lemma uint_full1 : forall x q, q = x + 4 -> 0 <= x -> x <= 1000000 -> x mod 4 = 0 ->
  bval x = 0 -> bval (x+1) = 0 -> bval (x+2) = 0 -> bval (x+3) = 0 -> UIntArray.full x 1 (0 :: nil) (stt Mw x q).
Proof.
  intros x q Hq H1 H2 H3 B1 B2 B3 B4. unfold UIntArray.full, store_array. simpl.
  eapply sepcon_rng with (mid := q); [lia | lia | | ].
  - replace (x + 0) with x by lia. apply uint_cell0; assumption || lia.
  - refine (conj (conj _ _) _); [reflexivity | reflexivity | apply emp_stt; lia].
Qed.

Lemma ptr_cell : forall x v q, q = x + 8 -> 0 <= x -> x <= 1000000 -> x mod 8 = 0 -> 0 <= v -> v <= 1000000 ->
  merge_int64 v 0 0 0 0 0 0 0 v ->
  bval x = v -> bval (x+1) = 0 -> bval (x+2) = 0 -> bval (x+3) = 0 -> bval (x+4) = 0 -> bval (x+5) = 0 -> bval (x+6) = 0 -> bval (x+7) = 0 ->
  store_ptr x v (stt Mw x q).
Proof.
  intros x v q Hq H1 H2 H3 H4 H5 Hm B1 B2 B3 B4 B5 B6 B7 B8. subst q. unfold store_ptr.
  split.
  - split.
    + unfold isvalidptr. assert (Hmax : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity).
      rewrite Hmax. cbn. unfold Arch64.aligned, Arch64.ptr_align. repeat split; lia.
    + unfold valid_ptr_value. assert (Hmax : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity). rewrite Hmax. lia.
  - cbn. apply (bytes8 x v v 0 0 0 0 0 0 0 Hm B1 B2 B3 B4 B5 B6 B7 B8).
Qed.

Lemma ptr_full1 : forall x v q, q = x + 8 -> 0 <= x -> x <= 1000000 -> x mod 8 = 0 -> 0 <= v -> v <= 1000000 ->
  merge_int64 v 0 0 0 0 0 0 0 v ->
  bval x = v -> bval (x+1) = 0 -> bval (x+2) = 0 -> bval (x+3) = 0 -> bval (x+4) = 0 -> bval (x+5) = 0 -> bval (x+6) = 0 -> bval (x+7) = 0 ->
  PtrArray.full x 1 (v :: nil) (stt Mw x q).
Proof.
  intros x v q Hq H1 H2 H3 H4 H5 Hm B1 B2 B3 B4 B5 B6 B7 B8. unfold PtrArray.full, store_array. simpl.
  eapply sepcon_rng with (mid := q); [lia | lia | | ].
  - unfold StorePtrAsElement.storeA. try (replace (x + 0 * ptr_size_Z) with x by lia). try (replace (x + 0) with x by lia).
    apply ptr_cell; assumption || lia.
  - refine (conj (conj _ _) _); [reflexivity | reflexivity | apply emp_stt; lia].
Qed.

Lemma vsl_min : forall N, 0 < N -> vsl_ok N (fun a => Z.min a N).
Proof.
  intros N HN a Ha. unfold vsetvl_rel. lia.
Qed.

Lemma znth_single0 : forall i, Znth i (0 :: nil) 0 = 0.
Proof. intro i. unfold Znth. destruct (Z.to_nat i) as [|n]; [reflexivity | destruct n; reflexivity]. Qed.

Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
  exists 124, 120, 104, 96, 116, 112, 0, 1, 1, 1, (0 :: nil), (0 :: nil), (0 :: nil), (0 :: nil), (fun a => Z.min a VLANES), (stt Mw 96 128).
  assert (H62 : two62 = 4611686018427387904) by reflexivity.
  assert (H64 : two64 = 18446744073709551616) by reflexivity.
  assert (Hv : vsl_ok VLANES (fun a => Z.min a VLANES)) by (apply vsl_min; unfold VLANES; lia).
  repeat split; try (rewrite ?H62, ?H64; lia); try reflexivity; try exact Hv.
  all: try (rewrite znth_single0; lia).
  - eapply sepcon_rng with (mid := 124); [lia | lia | | ].
    + eapply sepcon_rng with (mid := 120); [lia | lia | | ].
      * eapply sepcon_rng with (mid := 116); [lia | lia | | ].
        -- eapply sepcon_rng with (mid := 112); [lia | lia | | ].
           ++ eapply sepcon_rng with (mid := 104); [lia | lia | | ].
              ** replace 104 with (96 + 8) by lia.
                 apply ptr_full1; try (vm_compute; reflexivity); lia.
              ** replace 112 with (104 + 8) by lia.
                 apply ptr_full1; try (vm_compute; reflexivity); lia.
           ++ replace 116 with (112 + 4) by lia.
              apply uint_full1; try (vm_compute; reflexivity); lia.
        -- replace 120 with (116 + 4) by lia.
           apply uint_full1; try (vm_compute; reflexivity); lia.
      * replace 124 with (120 + 4) by lia.
        apply uint_full1; try (vm_compute; reflexivity); lia.
    + replace 128 with (124 + 4) by lia.
      apply uint_full1; try (vm_compute; reflexivity); lia.
Qed.
