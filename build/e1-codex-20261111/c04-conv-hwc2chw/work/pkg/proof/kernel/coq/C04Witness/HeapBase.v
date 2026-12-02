(* Reused byte-heap construction from W29 f32vclamp, Witness.v lines 43-261.
   No intrinsic contracts or axioms are copied. *)
From Coq Require Import ZArith List Lia FunctionalExtensionality.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Export Model.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope sets.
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

