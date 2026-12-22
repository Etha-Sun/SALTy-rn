(* Common machinery of the non-emptiness witnesses (concrete memory states): range-restricted memories, float/int cell
   arrays, generic full/undef_full lemmas.  Adapted from the W09 witness (reference package, read-only). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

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

Lemma rng_single_noninit : forall M p, M p = Noninit -> rng M p (p+1) = single_Noninit_mem p.
Proof.
  intros M p Hp. apply functional_extensionality; intro q. unfold rng, single_Noninit_mem.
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

Lemma noninit_rng : forall M p q, q = p+1 -> M p = Noninit -> store_byte_noninit p (stt M p q).
Proof.
  intros M p q Hq Hp. subst q. unfold store_byte_noninit. unfold stt; simpl.
  repeat split; try (sets_unfold; tauto). left. apply rng_single_noninit; auto.
Qed.

From Flocq Require Import IEEE754.Binary.
Definition zf : fp32 := B754_zero 24 128 false.
Lemma zf_bits : bits_of_float_value zf = Some 0.
Proof. vm_compute. reflexivity. Qed.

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

Lemma undef_float_rng : forall M x q, q = x+4 -> isvalidptr_float x ->
  (forall i, 0 <= i < 4 -> M (x+i) = Noninit) -> undef_store_float x (stt M x q).
Proof.
  intros M x q Hq Hv Hm. subst q. unfold undef_store_float, store_4byte_noninit.
  split; [exact Hv | ].
  pose proof (Hm 0 ltac:(lia)) as H0; rewrite Z.add_0_r in H0.
  pose proof (Hm 1 ltac:(lia)) as H1. pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
  apply four_rng; apply noninit_rng; auto; lia.
Qed.


Import ListNotations.

(* a float cell: its four little-endian bytes of bits_of_fp32 f are stored at x *)
Definition cell (M : Z -> mem_var) (x : Z) (f : fp32) : Prop :=
  isvalidptr_float x /\ 0 <= bits_of_fp32 f <= 4294967295 /\
  (forall i, 0 <= i < 4 -> M (x + i) = value ((bits_of_fp32 f / 2 ^ (8 * i)) mod 256)).

Fixpoint cells (M : Z -> mem_var) (x : Z) (F : list fp32) : Prop :=
  match F with
  | nil => True
  | f :: l => cell M x f /\ cells M (x + 4) l
  end.

Fixpoint mem_of (F : list fp32) (base : Z) : Z -> mem_var :=
  fun p => match F with
           | nil => Noninit
           | f :: l => if andb (Z.leb base p) (Z.ltb p (base + 4))
                       then value ((bits_of_fp32 f / 2 ^ (8 * (p - base))) mod 256)
                       else mem_of l (base + 4) p
           end.

Lemma merge4 : forall z, 0 <= z <= 4294967295 ->
  merge_int (z mod 256) ((z / 256) mod 256) ((z / 65536) mod 256) ((z / 16777216) mod 256) z.
Proof.
  intros z Hz. unfold merge_int, LittleEndian.merge_int.
  assert (E1 : z / 65536 = (z / 256) / 256) by (rewrite Z.div_div by lia; reflexivity).
  assert (E2 : z / 16777216 = (z / 256) / 256 / 256) by (rewrite Z.div_div by lia; rewrite Z.div_div by lia; reflexivity).
  rewrite E1, E2. clear E1 E2.
  pose proof (Z.div_mod z 256 ltac:(lia)) as D0.
  pose proof (Z.div_mod (z / 256) 256 ltac:(lia)) as D1.
  pose proof (Z.div_mod (z / 256 / 256) 256 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound z 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z / 256) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (z / 256 / 256) 256 ltac:(lia)).
  assert (Hm32 : z mod 2^32 = z) by (apply Z.mod_small; simpl; lia).
  assert (z / 256 / 256 / 256 < 256).
  { apply Z.div_lt_upper_bound; [lia | ]. apply Z.div_lt_upper_bound; [lia | ]. apply Z.div_lt_upper_bound; lia. }
  assert (0 <= z / 256 / 256 / 256) by (repeat apply Z.div_pos; lia).
  rewrite Hm32.
  remember (z / 256) as a. remember (a / 256) as b. remember (b / 256) as c.
  repeat rewrite Z.mod_mod by lia.
  change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216. rewrite (Z.mod_small c 256) by lia. lia.
Qed.

Lemma store_float_cell : forall M x f q, q = x + 4 -> cell M x f -> store_float x f (stt M x q).
Proof.
  intros M x f q Hq (Hv & Hb & Hm). subst q. unfold store_float.
  change (bits_of_float_value f) with (Some (bits_of_fp32 f)).
  split.
  - split; [exact Hv | exact Hb].
  - exists ((bits_of_fp32 f) mod 256), ((bits_of_fp32 f / 256) mod 256), ((bits_of_fp32 f / 65536) mod 256), ((bits_of_fp32 f / 16777216) mod 256).
    split.
    + apply merge4; exact Hb.
    + pose proof (Hm 0 ltac:(lia)) as H0. pose proof (Hm 1 ltac:(lia)) as H1.
      pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
      rewrite Z.add_0_r in H0. change (2 ^ (8 * 0)) with 1 in H0. rewrite Z.div_1_r in H0.
      change (2 ^ (8 * 1)) with 256 in H1. change (2 ^ (8 * 2)) with 65536 in H2. change (2 ^ (8 * 3)) with 16777216 in H3.
      apply four_rng; (eapply byte_rng; [lia | eassumption | apply Byte.eqm_refl]).
Qed.

Lemma cells_store : forall F M x0 lo hi, hi = lo + Zlength F -> cells M (x0 + lo * 4) F ->
  store_array_rec StoreFloatAsElement.storeA x0 lo hi F (stt M (x0 + lo * 4) (x0 + lo * 4 + 4 * Zlength F)).
Proof.
  induction F as [ | f l IH]; intros M x0 lo hi Hhi Hc; cbn [cells] in Hc; cbn [store_array_rec].
  - rewrite Zlength_nil in *. split. { split. { change (lo = hi). lia. } reflexivity. } apply emp_stt; lia.
  - rewrite Zlength_cons in *. pose proof (Zlength_nonneg l). destruct Hc as [Hf Hl].
    eapply sepcon_rng with (mid := x0 + lo * 4 + 4); [lia | lia | | ].
    + unfold StoreFloatAsElement.storeA. apply store_float_cell; [lia | exact Hf].
    + replace (stt M (x0 + lo * 4 + 4) (x0 + lo * 4 + 4 * Z.succ (Zlength l))) with (stt M (x0 + (lo + 1) * 4) (x0 + (lo + 1) * 4 + 4 * Zlength l)) by (f_equal; lia).
      apply (IH M x0 (lo + 1) hi); [lia | ].
      replace (x0 + (lo + 1) * 4) with (x0 + lo * 4 + 4) by lia. exact Hl.
Qed.

Lemma cells_mono : forall F M M' x, (forall p, x <= p -> M p = M' p) -> cells M x F -> cells M' x F.
Proof.
  induction F as [ | f l IH]; intros M M' x Hmm Hc; simpl in *; [exact I | ].
  destruct Hc as [(Hv & Hb & Hm) Hl]. split.
  - split; [exact Hv | split; [exact Hb | ]]. intros i Hi. rewrite <- Hmm by lia. apply Hm; lia.
  - eapply IH; [ | exact Hl]. intros p Hp. apply Hmm. lia.
Qed.

Lemma mem_of_cells : forall F x, 0 <= x -> x mod 4 = 0 -> x + 4 * Zlength F <= addr_max_unsigned ->
  Forall (fun f => 0 <= bits_of_fp32 f <= 4294967295) F -> cells (mem_of F x) x F.
Proof.
  induction F as [ | f l IH]; intros x H0 H4 Hmax Hb; cbn [cells]; [exact I | ].
  rewrite Zlength_cons in Hmax. pose proof (Zlength_nonneg l). inversion Hb; subst. split.
  - split; [ | split; [assumption | ]].
    + unfold isvalidptr_float, aligned_4. repeat split; lia.
    + intros i Hi.
      assert (H1 : Z.leb x (x + i) = true) by (apply Z.leb_le; lia).
      assert (H2 : Z.ltb (x + i) (x + 4) = true) by (apply Z.ltb_lt; lia).
      cbn [mem_of]. rewrite H1, H2. cbn [andb]. replace (x + i - x) with i by lia. reflexivity.
  - eapply cells_mono; [ | apply IH]; try lia; try assumption.
    + intros p Hp.
      assert (H1 : Z.ltb p (x + 4) = false) by (apply Z.ltb_ge; lia).
      cbn [mem_of]. rewrite H1, Bool.andb_false_r. reflexivity.
    + rewrite Z.add_mod by lia. rewrite H4. reflexivity.
Qed.

Lemma undef_cells : forall (k : nat) M x0 lo hi, hi = lo + Z.of_nat k -> (x0 + lo * 4) mod 4 = 0 -> 0 <= x0 + lo * 4 -> x0 + (lo + Z.of_nat k) * 4 <= addr_max_unsigned ->
  (forall p, x0 + lo * 4 <= p < x0 + (lo + Z.of_nat k) * 4 -> M p = Noninit) ->
  store_undef_array_rec StoreFloatAsElement.undefstoreA x0 lo hi k (stt M (x0 + lo * 4) (x0 + (lo + Z.of_nat k) * 4)).
Proof.
  induction k as [ | k IHk]; intros M x0 lo hi Hhi Hal H0 Hmax Hm.
  - cbn [store_undef_array_rec]. split. { change (lo = hi). lia. } apply emp_stt; lia.
  - cbn [store_undef_array_rec]. rewrite Nat2Z.inj_succ in *.
    eapply sepcon_rng with (mid := x0 + lo * 4 + 4); [lia | lia | | ].
    + unfold StoreFloatAsElement.undefstoreA. apply undef_float_rng; [lia | | ].
      * unfold isvalidptr_float, aligned_4. repeat split; lia.
      * intros i Hi. apply Hm. lia.
    + replace (x0 + lo * 4 + 4) with (x0 + (lo + 1) * 4) by lia.
      replace (x0 + (lo + Z.succ (Z.of_nat k)) * 4) with (x0 + (lo + 1 + Z.of_nat k) * 4) by lia.
      apply IHk; [lia | | lia | lia | ].
      * rewrite Z.mul_add_distr_r. replace (x0 + (lo * 4 + 1 * 4)) with (x0 + lo * 4 + 4) by lia.
        rewrite Z.add_mod by lia. rewrite Hal. reflexivity.
      * intros p Hp. apply Hm. lia.
Qed.


Lemma cells_range : forall F M M' x, (forall p, x <= p < x + 4 * Zlength F -> M p = M' p) -> cells M x F -> cells M' x F.
Proof.
  induction F as [ | f l IH]; intros M M' x Hmm Hc; cbn [cells] in Hc |- *; [exact I | ].
  rewrite Zlength_cons in Hmm. pose proof (Zlength_nonneg l).
  destruct Hc as [(Hv & Hb & Hm) Hl]. split.
  - split; [exact Hv | split; [exact Hb | ]]. intros i Hi. rewrite <- Hmm by lia. apply Hm; lia.
  - eapply IH; [ | exact Hl]. intros p Hp. apply Hmm. lia.
Qed.

(* int cells: the four little-endian bytes of v mod 2^32 *)
Definition icell (M : Z -> mem_var) (x : Z) (v : Z) : Prop :=
  isvalidptr_int x /\ Int.min_signed <= v <= Int.max_signed /\
  (forall i, 0 <= i < 4 -> M (x + i) = value (((v mod 2 ^ 32) / 2 ^ (8 * i)) mod 256)).

Fixpoint icells (M : Z -> mem_var) (x : Z) (T : list Z) : Prop :=
  match T with
  | nil => True
  | v :: l => icell M x v /\ icells M (x + 4) l
  end.

Fixpoint imem (T : list Z) (base : Z) : Z -> mem_var :=
  fun p => match T with
           | nil => Noninit
           | v :: l => if andb (Z.leb base p) (Z.ltb p (base + 4))
                       then value (((v mod 2 ^ 32) / 2 ^ (8 * (p - base))) mod 256)
                       else imem l (base + 4) p
           end.

Lemma store_int_icell : forall M x v q, q = x + 4 -> icell M x v -> store_int x v (stt M x q).
Proof.
  intros M x v q Hq (Hv & Hb & Hm). subst q. unfold store_int.
  pose proof (Z.mod_pos_bound v (2 ^ 32) ltac:(vm_compute; reflexivity)) as Hz.
  assert (Hz' : 0 <= v mod 2 ^ 32 <= 4294967295) by (change (2 ^ 32) with 4294967296 in Hz |- *; lia).
  split.
  - split; [exact Hv | lia].
  - exists ((v mod 2 ^ 32) mod 256), (((v mod 2 ^ 32) / 256) mod 256), (((v mod 2 ^ 32) / 65536) mod 256), (((v mod 2 ^ 32) / 16777216) mod 256).
    split.
    + pose proof (merge4 (v mod 2 ^ 32) Hz') as M4. unfold merge_int, LittleEndian.merge_int in M4 |- *.
      rewrite Z.mod_mod in M4 by lia. exact M4.
    + pose proof (Hm 0 ltac:(lia)) as H0. pose proof (Hm 1 ltac:(lia)) as H1.
      pose proof (Hm 2 ltac:(lia)) as H2. pose proof (Hm 3 ltac:(lia)) as H3.
      rewrite Z.add_0_r in H0. change (2 ^ (8 * 0)) with 1 in H0. rewrite Z.div_1_r in H0.
      change (2 ^ (8 * 1)) with 256 in H1. change (2 ^ (8 * 2)) with 65536 in H2. change (2 ^ (8 * 3)) with 16777216 in H3.
      apply four_rng; (eapply byte_rng; [lia | eassumption | apply Byte.eqm_refl]).
Qed.

Lemma icells_store : forall T M x0 lo hi, hi = lo + Zlength T -> icells M (x0 + lo * 4) T ->
  store_array_rec StoreIntAsElement.storeA x0 lo hi T (stt M (x0 + lo * 4) (x0 + lo * 4 + 4 * Zlength T)).
Proof.
  induction T as [ | f l IH]; intros M x0 lo hi Hhi Hc; cbn [icells] in Hc; cbn [store_array_rec].
  - rewrite Zlength_nil in *. split. { split. { change (lo = hi). lia. } reflexivity. } apply emp_stt; lia.
  - rewrite Zlength_cons in *. pose proof (Zlength_nonneg l). destruct Hc as [Hf Hl].
    eapply sepcon_rng with (mid := x0 + lo * 4 + 4); [lia | lia | | ].
    + unfold StoreIntAsElement.storeA. rewrite sizeof_int. apply store_int_icell; [lia | exact Hf].
    + replace (stt M (x0 + lo * 4 + 4) (x0 + lo * 4 + 4 * Z.succ (Zlength l))) with (stt M (x0 + (lo + 1) * 4) (x0 + (lo + 1) * 4 + 4 * Zlength l)) by (f_equal; lia).
      apply (IH M x0 (lo + 1) hi); [lia | ].
      replace (x0 + (lo + 1) * 4) with (x0 + lo * 4 + 4) by lia. exact Hl.
Qed.

Lemma icells_range : forall T M M' x, (forall p, x <= p -> M p = M' p) -> icells M x T -> icells M' x T.
Proof.
  induction T as [ | f l IH]; intros M M' x Hmm Hc; cbn [icells] in Hc |- *; [exact I | ].
  destruct Hc as [(Hv & Hb & Hm) Hl]. split.
  - split; [exact Hv | split; [exact Hb | ]]. intros i Hi. rewrite <- Hmm by lia. apply Hm; lia.
  - eapply IH; [ | exact Hl]. intros p Hp. apply Hmm. lia.
Qed.

Lemma imem_icells : forall T x, 0 <= x -> x mod 4 = 0 -> x + 4 * Zlength T <= addr_max_unsigned ->
  Forall (fun v => Int.min_signed <= v <= Int.max_signed) T -> icells (imem T x) x T.
Proof.
  induction T as [ | f l IH]; intros x H0 H4 Hmax Hb; cbn [icells]; [exact I | ].
  rewrite Zlength_cons in Hmax. pose proof (Zlength_nonneg l). inversion Hb; subst. split.
  - split; [ | split; [assumption | ]].
    + unfold isvalidptr_int, aligned_4. repeat split; lia.
    + intros i Hi.
      assert (H1 : Z.leb x (x + i) = true) by (apply Z.leb_le; lia).
      assert (H2 : Z.ltb (x + i) (x + 4) = true) by (apply Z.ltb_lt; lia).
      cbn [imem]. rewrite H1, H2. cbn [andb]. replace (x + i - x) with i by lia. reflexivity.
  - eapply icells_range; [ | apply IH]; try lia; try assumption.
    + intros p Hp.
      assert (H1 : Z.ltb p (x + 4) = false) by (apply Z.ltb_ge; lia).
      cbn [imem]. rewrite H1, Bool.andb_false_r. reflexivity.
    + rewrite Z.add_mod by lia. rewrite H4. reflexivity.
Qed.

