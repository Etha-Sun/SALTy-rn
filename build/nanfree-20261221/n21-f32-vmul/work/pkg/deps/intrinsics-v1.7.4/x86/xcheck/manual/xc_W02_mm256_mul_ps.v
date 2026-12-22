(* ===== FO block: order of binary32 bit patterns vs Flocq's Bcompare (no axioms) =====
   bcmp_bits : for non-NaN patterns a b in [0,2^32):  Bcompare (of32 a) (of32 b) = Some (Z.compare (sv a) (sv b)),
   sv = sign-magnitude integer value of the pattern (so +0 and -0 compare Eq).  bcmp_none : a NaN operand gives None. *)
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From X86Lib Require Import X86Base.

Definition fo_u31 (z : Z) : Z := z mod 2147483648.
Definition fo_sg (z : Z) : bool := 2147483648 <=? z.
Definition fo_sv (z : Z) : Z := if fo_sg z then - (fo_u31 z) else fo_u31 z.

Lemma fo_div_mod_of : forall a b q r, 0 < b -> 0 <= r < b -> a = b * q + r -> a / b = q /\ a mod b = r.
Proof.
  intros a b q r Hb Hr H. split.
  - symmetry. apply Z.div_unique_pos with (r := r); lia.
  - symmetry. apply Z.mod_unique_pos with (q := q); lia.
Qed.

Lemma fo_decomp : forall z, 0 <= z < 4294967296 ->
  exists s ex mx, 0 <= s <= 1 /\ 0 <= ex < 256 /\ 0 <= mx < 8388608 /\ z = s * 2147483648 + ex * 8388608 + mx.
Proof.
  intros z Hz.
  pose proof (Z.div_mod z 2147483648 ltac:(lia)) as H1. pose proof (Z.mod_pos_bound z 2147483648 ltac:(lia)) as B1.
  set (q1 := z / 2147483648) in *. set (r1 := z mod 2147483648) in *.
  pose proof (Z.div_mod r1 8388608 ltac:(lia)) as H2. pose proof (Z.mod_pos_bound r1 8388608 ltac:(lia)) as B2.
  set (q2 := r1 / 8388608) in *. set (r2 := r1 mod 8388608) in *.
  exists q1, q2, r2. repeat split; try lia.
Qed.

Lemma fo_u31_eq : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (s * 2147483648 + ex * 8388608 + mx) mod 2147483648 = ex * 8388608 + mx.
Proof.
  intros s ex mx Hs He Hm.
  destruct (fo_div_mod_of (s * 2147483648 + ex * 8388608 + mx) 2147483648 s (ex * 8388608 + mx) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.
Lemma fo_sg_eq : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (2147483648 <=? (s * 2147483648 + ex * 8388608 + mx)) = (s =? 1).
Proof. intros. destruct (Z.leb_spec 2147483648 (s * 2147483648 + ex * 8388608 + mx)), (Z.eqb_spec s 1); try reflexivity; lia. Qed.
Lemma fo_mx : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  (s * 2147483648 + ex * 8388608 + mx) mod 8388608 = mx.
Proof.
  intros s ex mx Hs He Hm.
  destruct (fo_div_mod_of (s * 2147483648 + ex * 8388608 + mx) 8388608 (s * 256 + ex) mx ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.
Lemma fo_ex : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  ((s * 2147483648 + ex * 8388608 + mx) / 8388608) mod 256 = ex.
Proof.
  intros s ex mx Hs He Hm.
  destruct (fo_div_mod_of (s * 2147483648 + ex * 8388608 + mx) 8388608 (s * 256 + ex) mx ltac:(lia) ltac:(lia) ltac:(lia)) as [Hd _].
  rewrite Hd. destruct (fo_div_mod_of (s * 256 + ex) 256 s ex ltac:(lia) ltac:(lia) ltac:(lia)) as [_ H]. exact H.
Qed.

Lemma fo_sv_eq : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  fo_sv (s * 2147483648 + ex * 8388608 + mx) = if s =? 1 then - (ex * 8388608 + mx) else ex * 8388608 + mx.
Proof.
  intros s ex mx Hs He Hm. unfold fo_sv, fo_sg, fo_u31.
  rewrite (fo_u31_eq s ex mx Hs He Hm), (fo_sg_eq s ex mx Hs He Hm). destruct (s =? 1); reflexivity.
Qed.

Lemma fo_aux_eq : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 ->
  Bits.binary_float_of_bits_aux 23 8 (s * 2147483648 + ex * 8388608 + mx) =
    if Zeq_bool ex 0 then (match mx with Z0 => F754_zero (s =? 1) | Zpos px => F754_finite (s =? 1) px (-149) | Zneg _ => F754_nan false xH end)
    else if Zeq_bool ex 255 then (match mx with Z0 => F754_infinity (s =? 1) | Zpos pl => F754_nan (s =? 1) pl | Zneg _ => F754_nan false xH end)
    else (match (mx + 8388608)%Z with Zpos px => F754_finite (s =? 1) px (ex + (-149) - 1) | _ => F754_nan false xH end).
Proof.
  intros s ex mx Hs He Hm.
  unfold Bits.binary_float_of_bits_aux, Bits.split_bits.
  change (Zpower 2 23) with 8388608; change (Zpower 2 8) with 256.
  rewrite (fo_mx s ex mx Hs He Hm), (fo_ex s ex mx Hs He Hm).
  assert (Hb : Z.leb (8388608 * 256) (s * 2147483648 + ex * 8388608 + mx) = (s =? 1)) by (apply (fo_sg_eq s ex mx Hs He Hm)).
  rewrite Hb. reflexivity.
Qed.

Lemma fo_of32_zero : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> mx = 0 ->
  of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_zero 24 128 (s =? 1).
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (fo_aux_eq s ex mx Hs He Hm). subst ex mx. simpl (Zeq_bool 0 0). intro Hv. reflexivity.
Qed.
Lemma fo_of32_inf : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 255 -> mx = 0 ->
  of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_infinity 24 128 (s =? 1).
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (fo_aux_eq s ex mx Hs He Hm). subst ex mx. simpl. intro Hv. reflexivity.
Qed.
Lemma fo_of32_sub : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 0 -> 0 < mx ->
  exists H, of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_finite 24 128 (s =? 1) (Z.to_pos mx) (-149) H.
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (fo_aux_eq s ex mx Hs He Hm). subst ex. simpl (Zeq_bool 0 0).
  destruct mx as [|p|p]; [lia | | lia]. intro Hv. eexists. reflexivity.
Qed.
Lemma fo_of32_norm : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> 0 < ex < 255 ->
  exists H, of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_finite 24 128 (s =? 1) (Z.to_pos (mx + 8388608)) (ex + (-149) - 1) H.
Proof.
  intros s ex mx Hs He Hm Hn.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (fo_aux_eq s ex mx Hs He Hm).
  assert (E0 : Zeq_bool ex 0 = false) by (destruct (Zeq_bool ex 0) eqn:E; [apply Zeq_bool_eq in E; lia | reflexivity]).
  assert (E1 : Zeq_bool ex 255 = false) by (destruct (Zeq_bool ex 255) eqn:E; [apply Zeq_bool_eq in E; lia | reflexivity]).
  rewrite E0, E1. destruct (mx + 8388608) as [|p|p] eqn:E; [lia | | lia].
  intro Hv. eexists. reflexivity.
Qed.

(* the three shapes of a non-NaN pattern *)
Lemma fo_shape : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex * 8388608 + mx <= 2139095040 ->
  (ex = 0 /\ mx = 0 /\ of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_zero 24 128 (s =? 1)) \/
  (ex = 255 /\ mx = 0 /\ of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_infinity 24 128 (s =? 1)) \/
  (exists M E H, 0 < M /\ M < 16777216 /\
     of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_finite 24 128 (s =? 1) (Z.to_pos M) E H /\
     ((ex = 0 /\ E = -149 /\ M = mx) \/ (0 < ex /\ ex < 255 /\ E = ex - 150 /\ M = mx + 8388608))).
Proof.
  intros s ex mx Hs He Hm Hk.
  destruct (Z.eq_dec ex 0) as [E0|E0].
  - destruct (Z.eq_dec mx 0) as [M0|M0].
    + left. repeat split; auto. apply fo_of32_zero; auto.
    + right. right. destruct (fo_of32_sub s ex mx Hs He Hm E0 ltac:(lia)) as [H HH].
      exists mx, (-149), H. repeat split; try lia. exact HH.
  - destruct (Z.eq_dec ex 255) as [E1|E1].
    + right. left. assert (mx = 0) by lia. repeat split; auto. apply fo_of32_inf; auto.
    + right. right. destruct (fo_of32_norm s ex mx Hs He Hm ltac:(lia)) as [H HH].
      exists (mx + 8388608), (ex + (-149) - 1), H. repeat split; try lia. exact HH.
Qed.

Lemma fo_lex : forall e1 e2 M1 M2, 0 < M1 < 16777216 -> 0 < M2 < 16777216 ->
  (match (e1 ?= e2)%Z with Eq => Pos.compare_cont Eq (Z.to_pos M1) (Z.to_pos M2) | Lt => Lt | Gt => Gt end)
  = (e1 * 16777216 + M1 ?= e2 * 16777216 + M2)%Z.
Proof.
  intros e1 e2 M1 M2 H1 H2.
  assert (Hp : forall p q : positive, Pos.compare_cont Eq p q = (Z.pos p ?= Z.pos q)%Z) by reflexivity.
  destruct (Z.compare_spec e1 e2) as [HE|HE|HE].
  - subst e2. rewrite Hp, !Z2Pos.id by lia. symmetry. apply Z.add_compare_mono_l.
  - symmetry. apply Z.compare_lt_iff. lia.
  - symmetry. apply Z.compare_gt_iff. lia.
Qed.

Lemma fo_cmp_mono : forall x1 x2 y1 y2 : Z, (x1 < x2 -> y1 < y2) -> (x1 = x2 -> y1 = y2) -> (x2 < x1 -> y2 < y1) ->
  (x1 ?= x2)%Z = (y1 ?= y2)%Z.
Proof.
  intros x1 x2 y1 y2 A B C.
  destruct (Z.compare_spec x1 x2) as [H|H|H]; destruct (Z.compare_spec y1 y2) as [H'|H'|H'].
  all: try reflexivity.
  all: exfalso.
  all: first [ specialize (A H) | specialize (B H) | specialize (C H) ].
  all: lia.
Qed.

Lemma fo_pcmp : forall M1 M2, 0 < M1 -> 0 < M2 -> (Z.to_pos M1 ?= Z.to_pos M2)%positive = (M1 ?= M2)%Z.
Proof. intros. rewrite <- (Z2Pos.id M1) at 2 by lia. rewrite <- (Z2Pos.id M2) at 2 by lia. reflexivity. Qed.

Lemma fo_bcmp : forall s1 ex1 mx1 s2 ex2 mx2,
  0 <= s1 <= 1 -> 0 <= ex1 < 256 -> 0 <= mx1 < 8388608 -> ex1 * 8388608 + mx1 <= 2139095040 ->
  0 <= s2 <= 1 -> 0 <= ex2 < 256 -> 0 <= mx2 < 8388608 -> ex2 * 8388608 + mx2 <= 2139095040 ->
  Binary.Bcompare 24 128 (of32 (s1 * 2147483648 + ex1 * 8388608 + mx1)) (of32 (s2 * 2147483648 + ex2 * 8388608 + mx2))
  = Some (Z.compare (fo_sv (s1 * 2147483648 + ex1 * 8388608 + mx1)) (fo_sv (s2 * 2147483648 + ex2 * 8388608 + mx2))).
Proof.
  intros s1 ex1 mx1 s2 ex2 mx2 Hs1 He1 Hm1 Hk1 Hs2 He2 Hm2 Hk2.
  rewrite (fo_sv_eq s1 ex1 mx1 Hs1 He1 Hm1), (fo_sv_eq s2 ex2 mx2 Hs2 He2 Hm2).
  remember (if s1 =? 1 then - (ex1 * 8388608 + mx1) else ex1 * 8388608 + mx1) as V1 eqn:HV1.
  remember (if s2 =? 1 then - (ex2 * 8388608 + mx2) else ex2 * 8388608 + mx2) as V2 eqn:HV2.
  destruct (fo_shape s1 ex1 mx1 Hs1 He1 Hm1 Hk1) as [(E1 & F1 & G1) | [(E1 & F1 & G1) | (M1 & e1 & H1 & P1 & Q1 & G1 & R1)]];
  destruct (fo_shape s2 ex2 mx2 Hs2 He2 Hm2 Hk2) as [(E2 & F2 & G2) | [(E2 & F2 & G2) | (M2 & e2 & H2 & P2 & Q2 & G2 & R2)]];
  rewrite G1, G2; unfold Binary.Bcompare, BinarySingleNaN.Bcompare; simpl B2BSN;
  assert (s1 = 0 \/ s1 = 1) as [S1|S1] by lia; assert (s2 = 0 \/ s2 = 1) as [S2|S2] by lia; subst s1 s2;
  try subst ex1 mx1; try subst ex2 mx2; cbn in HV1, HV2 |- *.
  all: try destruct R1 as [(Ra1 & Rb1 & Rc1) | (Ra1 & Rb1 & Rc1 & Rd1)].
  all: try destruct R2 as [(Ra2 & Rb2 & Rc2) | (Ra2 & Rb2 & Rc2 & Rd2)].
  all: f_equal.
  all: try rewrite fo_pcmp by lia.
  all: try (destruct (Z.compare_spec e1 e2) as [HE|HE|HE]).
  all: try (destruct (Z.compare_spec M1 M2) as [HM|HM|HM]).
  all: destruct (Z.compare_spec V1 V2) as [HV|HV|HV].
  all: first [ reflexivity | (exfalso; lia) ].
Qed.

Lemma fo_isnan32 : forall z, 0 <= z < 4294967296 -> isnan32 z = (2139095040 <? z mod 2147483648).
Proof.
  intros z Hz. unfold isnan32.
  assert (Hl : Z.land z 2147483647 = z mod 2147483648).
  { replace 2147483647 with (Z.ones 31) by reflexivity. rewrite Z.land_ones by lia. reflexivity. }
  rewrite Hl. reflexivity.
Qed.

Lemma fo_of32_nan : forall s ex mx, 0 <= s <= 1 -> 0 <= ex < 256 -> 0 <= mx < 8388608 -> ex = 255 -> 0 < mx ->
  exists s' pl H, of32 (s * 2147483648 + ex * 8388608 + mx) = Binary.B754_nan 24 128 s' pl H.
Proof.
  intros s ex mx Hs He Hm E1 E2.
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits, Binary.FF2B.
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl (s * 2147483648 + ex * 8388608 + mx)). intro Hv.
  revert Hv. rewrite (fo_aux_eq s ex mx Hs He Hm). subst ex. simpl (Zeq_bool 255 0). simpl (Zeq_bool 255 255).
  destruct mx as [|p|p]; [lia | | lia]. intro Hv. eexists. eexists. eexists. reflexivity.
Qed.

(* NaN operand: no ordering *)
Lemma fo_bcmp_nan : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> isnan32 a = true \/ isnan32 b = true ->
  Binary.Bcompare 24 128 (of32 a) (of32 b) = None.
Proof.
  assert (Hn : forall z, 0 <= z < 4294967296 -> isnan32 z = true -> exists s' pl H, of32 z = Binary.B754_nan 24 128 s' pl H).
  { intros z Hz Hn. rewrite fo_isnan32 in Hn by lia.
    destruct (fo_decomp z Hz) as (s & ex & mx & Hs & He & Hm & ->).
    rewrite fo_u31_eq in Hn by assumption. apply Z.ltb_lt in Hn.
    apply fo_of32_nan; lia. }
  intros a b Ha Hb [H|H].
  - destruct (Hn a Ha H) as (s' & pl & H' & E). rewrite E. reflexivity.
  - destruct (Hn b Hb H) as (s' & pl & H' & E). rewrite E.
    unfold Binary.Bcompare, BinarySingleNaN.Bcompare. destruct (of32 a); reflexivity.
Qed.

Lemma fo_bcmp_bits : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> isnan32 a = false -> isnan32 b = false ->
  Binary.Bcompare 24 128 (of32 a) (of32 b) = Some (Z.compare (fo_sv a) (fo_sv b)).
Proof.
  intros a b Ha Hb Na Nb.
  rewrite fo_isnan32 in Na, Nb by lia.
  destruct (fo_decomp a Ha) as (s1 & ex1 & mx1 & Hs1 & He1 & Hm1 & ->).
  destruct (fo_decomp b Hb) as (s2 & ex2 & mx2 & Hs2 & He2 & Hm2 & ->).
  rewrite fo_u31_eq in Na by assumption. rewrite fo_u31_eq in Nb by assumption.
  apply Z.ltb_ge in Na. apply Z.ltb_ge in Nb.
  apply fo_bcmp; try assumption.
Qed.

(* sign-magnitude value versus the library's "key" order (RmaxF32.Core.key): the pattern-level facts used by the callers *)
Lemma fo_sv_range : forall z, 0 <= z < 4294967296 -> - 2147483648 < fo_sv z < 2147483648.
Proof.
  intros z Hz. unfold fo_sv, fo_sg, fo_u31.
  pose proof (Z.mod_pos_bound z 2147483648 ltac:(lia)). destruct (2147483648 <=? z); lia.
Qed.

(* ===== W02 block: the package's multiplication lane (avx_mul_ps) equals the library's l_mul_ps ===== *)
Lemma w02_bit22 : forall z, 0 <= z -> Z.testbit z 22 = (4194304 <=? z mod 8388608).
Proof.
  intros z Hz.
  assert (E : Z.testbit z 22 = Z.testbit (Z.shiftr z 22) 0) by (rewrite Z.shiftr_spec by lia; reflexivity).
  assert (Hx : forall x, Z.testbit x 0 = (x mod 2 =? 1)).
  { intro x. pose proof (Z.bit0_mod x) as Hm. destruct (Z.testbit x 0); simpl in Hm; rewrite <- Hm; reflexivity. }
  rewrite E, Hx, Z.shiftr_div_pow2 by lia. change (2 ^ 22) with 4194304.
  destruct (Z.eqb_spec ((z / 4194304) mod 2) 1) as [H|H]; destruct (Z.leb_spec 4194304 (z mod 8388608)) as [H'|H'];
    try reflexivity; exfalso; zlia.
Qed.

Lemma w02_land_c : forall z, 0 <= z -> z mod 8388608 < 4194304 -> Z.land z 4194304 = 0.
Proof.
  intros z Hz H. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  change 4194304 with (2 ^ 22). rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 22 n) as [E|E].
  - subst n. rewrite w02_bit22 by lia. rewrite (proj2 (Z.leb_gt _ _) H). reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma w02_quiet : forall z, 0 <= z < 4294967296 ->
  Z.lor z 4194304 = if z mod 8388608 <? 4194304 then z + 4194304 else z.
Proof.
  intros z Hz. destruct (Z.ltb_spec (z mod 8388608) 4194304) as [H|H].
  - pose proof (Z.add_lor_land z 4194304) as E. rewrite (w02_land_c z ltac:(lia) H) in E. lia.
  - apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec. change 4194304 with (2 ^ 22). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 22 n) as [E|E].
    + subst n. rewrite w02_bit22 by lia. rewrite (proj2 (Z.leb_le _ _) H). reflexivity.
    + rewrite orb_false_r. reflexivity.
Qed.

Lemma w02_nanb : forall z, 0 <= z < 4294967296 ->
  (((z / 8388608) mod 256 =? 255) && negb (z mod 8388608 =? 0)) = isnan32 z.
Proof.
  intros z Hz. rewrite fo_isnan32 by lia. apply Bool.eq_iff_eq_true.
  rewrite andb_true_iff, negb_true_iff, Z.eqb_eq, Z.eqb_neq, Z.ltb_lt. zlia.
Qed.

Lemma w02_isnan : forall z, 0 <= z < 4294967296 -> Binary.is_nan 24 128 (of32 z) = isnan32 z.
Proof.
  intros z Hz. destruct (isnan32 z) eqn:N.
  - rewrite fo_isnan32 in N by lia. apply Z.ltb_lt in N.
    destruct (fo_decomp z Hz) as (s & ex & mx & Hs & He & Hm & ->).
    rewrite fo_u31_eq in N by assumption.
    destruct (fo_of32_nan s ex mx Hs He Hm ltac:(lia) ltac:(lia)) as (s' & pl & H & E). rewrite E. reflexivity.
  - rewrite fo_isnan32 in N by lia. apply Z.ltb_ge in N.
    destruct (fo_decomp z Hz) as (s & ex & mx & Hs & He & Hm & ->).
    rewrite fo_u31_eq in N by assumption.
    destruct (fo_shape s ex mx Hs He Hm N) as [(E1 & F1 & G1) | [(E1 & F1 & G1) | (M & e & H & P & Q & G & R)]];
      [rewrite G1 | rewrite G1 | rewrite G]; reflexivity.
Qed.

Lemma w02_isnan_f : forall r : fp32, Binary.is_nan 24 128 r = isnan32 (bits32 r).
Proof.
  intros r. rewrite <- (w02_isnan (bits32 r) (bits32_range r)). rewrite of32_bits32. reflexivity.
Qed.

Lemma w02_bmult_sel : forall s1 s2 x y,
  (Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl s1 mode_NE x y) = false ->
   Binary.Bmult 24 128 eq_refl eq_refl s1 mode_NE x y = Binary.Bmult 24 128 eq_refl eq_refl s2 mode_NE x y) /\
  (Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl s1 mode_NE x y) = true ->
   Binary.Bmult 24 128 eq_refl eq_refl s2 mode_NE x y = proj1_sig (s2 x y)).
Proof.
  intros s1 s2 x y. unfold Binary.Bmult.
  destruct (BinarySingleNaN.Bmult mode_NE (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y)) as [s|s| |s m e H0]; simpl.
  - split; intro H; [reflexivity | discriminate H].
  - split; intro H; [reflexivity | discriminate H].
  - split; intro H; [discriminate H | apply Binary.build_nan_correct].
  - split; intro H; [reflexivity | discriminate H].
Qed.

Lemma w02_dnan : bits_of_fp32 (proj1_sig (X86Lib.X86Base.dn2 (fp32_of_bits 0) (fp32_of_bits 0))) = 4290772992.
Proof. vm_compute. reflexivity. Qed.

Lemma w02_lane : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  bits_of_fp32
    (if ((a / 8388608) mod 256 =? 255) && negb (a mod 8388608 =? 0)
     then fp32_of_bits (if a mod 8388608 <? 4194304 then a + 4194304 else a)
     else if ((b / 8388608) mod 256 =? 255) && negb (b mod 8388608 =? 0)
     then fp32_of_bits (if b mod 8388608 <? 4194304 then b + 4194304 else b)
     else if ((bits_of_fp32 (fp32_mul (fp32_of_bits a) (fp32_of_bits b)) / 8388608) mod 256 =? 255) &&
             negb (bits_of_fp32 (fp32_mul (fp32_of_bits a) (fp32_of_bits b)) mod 8388608 =? 0)
     then fp32_of_bits 4290772992
     else fp32_mul (fp32_of_bits a) (fp32_of_bits b))
  = X86Lib.X86Base.l_mul_ps a b.
Proof.
  intros a b Ha Hb.
  unfold X86Lib.X86Base.l_mul_ps, X86Lib.X86Base.nan2, X86Lib.X86Base.core_mul, X86Lib.X86Base.quiet.
  rewrite (w02_nanb a Ha), (w02_nanb b Hb).
  assert (Hqa : forall z, 0 <= z < 4294967296 -> 0 <= (if z mod 8388608 <? 4194304 then z + 4194304 else z) < 4294967296).
  { intros z Hz. destruct (Z.ltb_spec (z mod 8388608) 4194304); zlia. }
  destruct (isnan32 a) eqn:Na; cbv iota.
  { rewrite bof by (apply Hqa; lia). rewrite (w02_quiet a Ha). reflexivity. }
  destruct (isnan32 b) eqn:Nb; cbv iota.
  { rewrite bof by (apply Hqa; lia). rewrite (w02_quiet b Hb). reflexivity. }
  assert (Hr : forall r : fp32, 0 <= bits_of_fp32 r < 4294967296) by (intro r; exact (bits32_range r)).
  rewrite (w02_nanb (bits_of_fp32 (fp32_mul (fp32_of_bits a) (fp32_of_bits b))) (Hr _)).
  change (fp32_mul (fp32_of_bits a) (fp32_of_bits b))
    with (Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_NE (of32 a) (of32 b)).
  change (bits_of_fp32 (Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_NE (of32 a) (of32 b)))
    with (bits32 (Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_NE (of32 a) (of32 b))).
  rewrite <- (w02_isnan_f (Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_NE (of32 a) (of32 b))).
  pose proof (w02_bmult_sel fp32_binary_nan X86Lib.X86Base.dn2 (of32 a) (of32 b)) as (HS1 & HS2).
  destruct (Binary.is_nan 24 128 (Binary.Bmult 24 128 eq_refl eq_refl fp32_binary_nan mode_NE (of32 a) (of32 b))) eqn:HN; cbv iota.
  - rewrite bof by lia. unfold bits32. rewrite (HS2 eq_refl). vm_compute. reflexivity.
  - unfold bits32. rewrite <- (HS1 eq_refl). reflexivity.
Qed.

Lemma xc_W02_mm256_mul_ps : forall (X : list Z) (Y : list Z), Zlength X = 8 -> X86Lib.Xtac.lanes_ok X -> Zlength Y = 8 -> X86Lib.Xtac.lanes_ok Y -> X86Lib.X86Lib.R_mm256_mul_ps X Y (X86Lanes.AvxLists.avx_mul_list X Y).
Proof. intros; xdestr; cbv beta delta [X86Lanes.AvxLists.avx_mul_list X86Lanes.LaneBase.of32 X86Lanes.AvxLanes.avx_mul_ps X86Lanes.AvxLists.amap2 X86Lanes.LaneBase.bits32 X86Lanes.LaneBase.quiet_nan X86Lanes.LaneBase.nan_bits X86Lanes.AvxLists.agen X86Lanes.LaneBase.quiet_bits X86Lib.X86Lib.x86_mm256_mul_ps X86Lib.X86Base.l_mul_ps X86Lib.X86Base.lw2 X86Lib.X86Base.nan2 X86Lib.X86Base.core_mul X86Lib.X86Base.agen X86Lib.X86Base.quiet X86Lib.X86Base.isnan32 X86Lib.X86Base.dn2 X86Lib.X86Base.of32 X86Lib.X86Base.bits32 X86Lib.X86Base.dnan_f X86Lib.X86Base.dnan_pl]; xcomp; xsimpl;
  unfold X86Lib.X86Lib.R_mm256_mul_ps; split;
  [ reflexivity
  | intros j Hj;
    assert (Hj' : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia;
    destruct Hj' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    cbv [Znth]; simpl; unfold X86Lib.X86Base.ok_mul_ps; left; apply w02_lane; assumption ].
Qed.
