(* Non-emptiness witness for spec.c::equivalent's Require.
   The statement `equivalent_pre_satisfiable` is NOT written here: proof/check.py generates it from the QCP goal
   `equivalent_partial_solve_wit_1_pure` (the Require of spec.c::equivalent, local-variable cells dropped) and prepends it.
   Concrete instance: output_pixels = 1, channels = 4 (one float per row), output_increment = 0, input_offset = 0.
   Layout (bytes): input pointer array [16,48) = four pointers all equal to fb = 56; weights [48,56) = {+0.0, +0.0};
   source window F [56,72) = four +0.0; out_sse [72,76) and out_rvv [76,80) = one initialised +0.0 each. *)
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

Lemma four_rng : forall (P1 P2 P3 P4 : Assertion) M x,
  P1 (stt M x (x+1)) -> P2 (stt M (x+1) (x+2)) -> P3 (stt M (x+2) (x+3)) -> P4 (stt M (x+3) (x+4)) ->
  (P1 ** (P2 ** (P3 ** P4))) (stt M x (x+4)).
Proof.
  intros. eapply sepcon_rng with (mid := x+1); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+2); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+3); [lia|lia|assumption|assumption].
Qed.

Lemma eight_rng : forall (P1 P2 P3 P4 P5 P6 P7 P8 : Assertion) M x,
  P1 (stt M x (x+1)) -> P2 (stt M (x+1) (x+2)) -> P3 (stt M (x+2) (x+3)) -> P4 (stt M (x+3) (x+4)) ->
  P5 (stt M (x+4) (x+5)) -> P6 (stt M (x+5) (x+6)) -> P7 (stt M (x+6) (x+7)) -> P8 (stt M (x+7) (x+8)) ->
  (P1 ** (P2 ** (P3 ** (P4 ** (P5 ** (P6 ** (P7 ** P8))))))) (stt M x (x+8)).
Proof.
  intros P1 P2 P3 P4 P5 P6 P7 P8 M x H1 H2 H3 H4 H5 H6 H7 H8.
  eapply sepcon_rng with (mid := x+1); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+2); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+3); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+4); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+5); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+6); [lia|lia|assumption|].
  eapply sepcon_rng with (mid := x+7); [lia|lia|assumption|assumption].
Qed.

From Flocq Require Import IEEE754.Binary.
Definition zf : fp32 := B754_zero 24 128 false.
Lemma zf_bits : bits_of_float_value zf = Some 0.
Proof. vm_compute. reflexivity. Qed.

Lemma store_float_zero : forall M x q, q = x+4 -> isvalidptr_float x ->
  (forall i, 0 <= i < 4 -> M (x+i) = value 0) -> store_float x zf (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold store_float. rewrite zf_bits.
  split.
  - split; [exact Hv | ]. split; [lia | vm_compute; discriminate].
  - exists 0, 0, 0, 0. split.
    + vm_compute; reflexivity.
    + pose proof (Hm 0 ltac:(lia)) as H0; rewrite Z.add_0_r in H0.
      pose proof (Hm 1 ltac:(lia)) as H1. pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
      apply four_rng; apply (byte_rng _ _ _ 0 0); try lia; auto; apply Byte.eqm_refl.
Qed.

Lemma valid_float : forall x, x mod 4 = 0 -> 0 <= x -> x <= 1000100 -> isvalidptr_float x.
Proof.
  intros x H1 H2 H3. unfold isvalidptr_float, aligned_4. repeat split; try lia.
  assert (addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity). lia.
Qed.

(* bytes of the model: the four pointers of the input array hold fb = 56 (little endian: 56,0,...,0); everything else is 0 *)
Definition M0 : Z -> mem_var := fun p =>
  if andb (Z.leb 16 p) (Z.ltb p 48) then (if Z.eqb (p mod 8) 0 then value 56 else value 0) else value 0.

Lemma M0_lead : forall x, x mod 8 = 0 -> 16 <= x -> x + 8 <= 48 -> M0 x = value 56.
Proof.
  intros x Hx H1 H2. unfold M0.
  assert (Z.leb 16 x = true) by (apply Z.leb_le; lia). assert (Z.ltb x 48 = true) by (apply Z.ltb_lt; lia).
  assert (Z.eqb (x mod 8) 0 = true) by (apply Z.eqb_eq; lia).
  rewrite H, H0, H3. reflexivity.
Qed.

Lemma M0_rest : forall x i, x mod 8 = 0 -> 16 <= x -> x + 8 <= 48 -> 1 <= i < 8 -> M0 (x+i) = value 0.
Proof.
  intros x i Hx H1 H2 Hi. unfold M0.
  assert (Z.leb 16 (x+i) = true) by (apply Z.leb_le; lia). assert (Z.ltb (x+i) 48 = true) by (apply Z.ltb_lt; lia).
  assert (Z.eqb ((x+i) mod 8) 0 = false) as E.
  { apply Z.eqb_neq. intro Hc. rewrite Z.add_mod in Hc by lia. rewrite Hx, Z.add_0_l, Z.mod_mod in Hc by lia.
    rewrite Z.mod_small in Hc by lia. lia. }
  rewrite H, H0, E. reflexivity.
Qed.

Lemma M0_zero : forall p, (p < 16 \/ 48 <= p) -> M0 p = value 0.
Proof.
  intros p Hp. unfold M0.
  destruct (Z.leb_spec 16 p), (Z.ltb_spec p 48); simpl; try reflexivity; exfalso; lia.
Qed.

Lemma store_ptr_56 : forall x q, q = x+8 -> x mod 8 = 0 -> 16 <= x -> x + 8 <= 48 -> store_ptr x 56 (stt M0 x q).
Proof.
  intros x q Hq Hx H1 H2. subst q. unfold store_ptr. cbn [ptr_size].
  split.
  - assert (Hmax : addr_max_unsigned = 18446744073709551615) by (vm_compute; reflexivity).
    unfold isvalidptr, valid_ptr_value. unfold_arch.
    repeat split; try lia. unfold Arch64.aligned, Arch64.ptr_align. lia.
  - exists 56, 0, 0, 0, 0, 0, 0, 0. split.
    + vm_compute. reflexivity.
    + apply eight_rng.
      * apply (byte_rng M0 x (x+1) 56 56); [lia | apply M0_lead; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+1) (x+2) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+2) (x+3) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+3) (x+4) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+4) (x+5) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+5) (x+6) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+6) (x+7) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
      * apply (byte_rng M0 (x+7) (x+8) 0 0); [lia | apply M0_rest; lia | apply Byte.eqm_refl].
Qed.

Lemma fel : forall x lo q, q = x + lo * 4 + 4 -> x mod 4 = 0 -> 48 <= x + lo * 4 -> x + lo * 4 + 4 <= 80 ->
  StoreFloatAsElement.storeA x lo zf (stt M0 (x + lo * 4) q).
Proof.
  intros x lo q Hq Hx H1 H2. subst q. unfold StoreFloatAsElement.storeA.
  replace (x + lo * sizeof(FLOAT)) with (x + lo * 4) by (vm_compute; reflexivity).
  apply store_float_zero; [lia | | intros i Hi; apply M0_zero; lia].
  apply valid_float; [ | lia | lia ].
  rewrite Z.add_mod by lia. rewrite Hx, Z.mod_mul by lia. reflexivity.
Qed.

Lemma farr : forall n x lo, x mod 4 = 0 -> 48 <= x + lo * 4 -> x + (lo + Z.of_nat n) * 4 <= 80 ->
  store_array_rec StoreFloatAsElement.storeA x lo (lo + Z.of_nat n) (repeat zf n) (stt M0 (x + lo * 4) (x + (lo + Z.of_nat n) * 4)).
Proof.
  induction n; intros x lo Hx H1 H2.
  - simpl. refine (conj (conj _ _) _); [ change (lo = lo + 0); lia | reflexivity | apply emp_stt; lia ].
  - rewrite Nat2Z.inj_succ in *. simpl.
    eapply sepcon_rng with (mid := x + lo * 4 + 4); [lia | lia | | ].
    + apply fel; lia.
    + replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
      replace (x + lo * 4 + 4) with (x + (lo + 1) * 4) by lia.
      apply IHn; lia.
Qed.

Lemma floats_zero : forall n x, x mod 4 = 0 -> 48 <= x -> x + Z.of_nat n * 4 <= 80 ->
  FloatArray.full x (Z.of_nat n) (repeat zf n) (stt M0 x (x + Z.of_nat n * 4)).
Proof.
  intros n x Hx H1 H2. unfold FloatArray.full, store_array.
  pose proof (farr n x 0 Hx ltac:(lia) ltac:(lia)) as H.
  replace (x + 0 * 4) with x in H by lia. replace (x + (0 + Z.of_nat n) * 4) with (x + Z.of_nat n * 4) in H by lia.
  replace (0 + Z.of_nat n) with (Z.of_nat n) in H by lia. exact H.
Qed.

Lemma pel : forall x lo y q, y = x + lo * 8 -> q = y + 8 -> x mod 8 = 0 -> 16 <= y -> y + 8 <= 48 ->
  StorePtrAsElement.storeA x lo 56 (stt M0 y q).
Proof.
  intros x lo y q Hy Hq Hx H1 H2. subst y q. unfold StorePtrAsElement.storeA.
  replace (x + lo * ptr_size_Z) with (x + lo * 8) by (vm_compute; reflexivity).
  apply store_ptr_56; [lia | | lia | lia].
  rewrite Z.add_mod by lia. rewrite Hx, Z.mod_mul by lia. reflexivity.
Qed.

Lemma ptrs_56 : PtrArray.full 16 4 (56 :: 56 :: 56 :: 56 :: nil) (stt M0 16 48).
Proof.
  unfold PtrArray.full, store_array. cbn [store_array_rec].
  eapply sepcon_rng with (mid := 24); [lia | lia | | ].
  { apply pel; first [lia | reflexivity]. }
  eapply sepcon_rng with (mid := 32); [lia | lia | | ].
  { apply pel; first [lia | reflexivity]. }
  eapply sepcon_rng with (mid := 40); [lia | lia | | ].
  { apply pel; first [lia | reflexivity]. }
  eapply sepcon_rng with (mid := 48); [lia | lia | | ].
  { apply pel; first [lia | reflexivity]. }
  refine (conj (conj _ _) _); [ change (0 + 1 + 1 + 1 + 1 = 4); lia | reflexivity | apply emp_stt; lia ].
Qed.

Ltac dec := vm_compute; first [ reflexivity | (intros; discriminate) | tauto ].

Lemma rows_ok : ib_rows_ok (56 :: 56 :: 56 :: 56 :: nil) 0 56 (4 ÷ 4) (Zlength (zf :: zf :: zf :: zf :: nil)) 1.
Proof.
  unfold ib_rows_ok. intros q Hq.
  assert (Hq' : q = 0 \/ q = 1 \/ q = 2 \/ q = 3) by lia.
  destruct Hq' as [-> | [-> | [-> | ->]]]; unfold ib_addr; repeat split; dec.
Qed.

Lemma spatial_ok : (PtrArray.full 16 (4 * 1) (56 :: 56 :: 56 :: 56 :: nil) **
  FloatArray.full 48 (2 * 1) (zf :: zf :: nil) **
  InFloatArray.full 56 (Zlength (zf :: zf :: zf :: zf :: nil)) (zf :: zf :: zf :: zf :: nil) **
  OutFloatArray.full 72 (Zlength (zf :: nil)) (zf :: nil) **
  OutFloatArray.full 76 (Zlength (zf :: nil)) (zf :: nil)) (stt M0 16 80).
Proof.
  eapply sepcon_rng with (mid := 76); [lia | lia | | unfold OutFloatArray.full; exact (floats_zero 1 76 ltac:(reflexivity) ltac:(lia) ltac:(lia))].
  eapply sepcon_rng with (mid := 72); [lia | lia | | unfold OutFloatArray.full; exact (floats_zero 1 72 ltac:(reflexivity) ltac:(lia) ltac:(lia))].
  eapply sepcon_rng with (mid := 56); [lia | lia | | unfold InFloatArray.full; exact (floats_zero 4 56 ltac:(reflexivity) ltac:(lia) ltac:(lia))].
  eapply sepcon_rng with (mid := 48); [lia | lia | | exact (floats_zero 2 48 ltac:(reflexivity) ltac:(lia) ltac:(lia))].
  exact ptrs_56.
Qed.

Theorem equivalent_pre_nonempty : equivalent_pre_satisfiable.
Proof.
  exists 0, 76, 72, 48, 0, 16, 4, 1, 56, (zf :: nil), (zf :: zf :: nil), (zf :: zf :: zf :: zf :: nil),
         (56 :: 56 :: 56 :: 56 :: nil), (stt M0 16 80).
  unfold two62, two64, ib_geom.
  repeat (first [ exact spatial_ok | exact rows_ok | split ]).
  all: try dec.
  all: try lia.
Qed.
