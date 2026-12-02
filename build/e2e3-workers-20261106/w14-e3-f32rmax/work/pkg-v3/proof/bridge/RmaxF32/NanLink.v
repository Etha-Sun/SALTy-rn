(* The bit-level NaN test isnanb (Core.v) agrees with the QCP-level fp32_isNaN. *)
From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From RmaxF32 Require Import LaneBase Core.
Local Open Scope Z_scope.

Lemma isnanb_fields : forall z, 0 <= z ->
  (isnanb z = true <-> (z / 8388608) mod 256 = 255 /\ 0 < z mod 8388608).
Proof.
  intros z Hz. unfold isnanb. rewrite Z.ltb_lt.
  set (m := z mod 8388608). set (q := z / 8388608).
  assert (Hm : 0 <= m < 8388608) by (subst m; apply Z.mod_pos_bound; lia).
  assert (Hz' : z = q * 8388608 + m) by (subst q m; pose proof (Z.div_mod z 8388608 ltac:(lia)); lia).
  set (e := q mod 256). set (q1 := q / 256).
  assert (He : 0 <= e < 256) by (subst e; apply Z.mod_pos_bound; lia).
  assert (Hq : q = 256 * q1 + e) by (subst e q1; pose proof (Z.div_mod q 256 ltac:(lia)); lia).
  assert (Hz2 : z = q1 * 2147483648 + (e * 8388608 + m)) by (rewrite Hz', Hq; ring).
  assert (Hlow : 0 <= e * 8388608 + m < 2147483648) by nia.
  assert (Hmod : z mod 2147483648 = e * 8388608 + m).
  { rewrite Hz2. rewrite Z.add_comm. rewrite Z.mod_add by lia. apply Z.mod_small. exact Hlow. }
  rewrite Hmod. fold m. fold q. fold e.
  split.
  - intros H. assert (e = 255 \/ e < 255) as [E|E] by lia; [split; [exact E|]; nia|].
    exfalso. nia.
  - intros [E H]. rewrite E. lia.
Qed.

Lemma nan_bits_isnanb : forall x, Binary.is_nan 24 128 x = true -> isnanb (bits32 x) = true.
Proof.
  intros x Hx. pose proof (bits32_range x) as Hb. unfold M32 in Hb.
  apply isnanb_fields; [lia|].
  destruct x as [s|s|s pl Hpl|s m e Hf]; simpl in Hx; try discriminate.
  assert (Hr : Bits.split_bits 23 8 (bits32 (B754_nan 24 128 s pl Hpl)) = (s, Z.pos pl, 255)).
  { exact (Bits.split_bits_of_binary_float_correct 23 8 (eq_refl _) (eq_refl _) (B754_nan 24 128 s pl Hpl)). }
  unfold Bits.split_bits in Hr. injection Hr as H1 H2 H3.
  change (Zpower 2 23) with 8388608 in H2, H3. change (Zpower 2 8) with 256 in H3.
  split; [exact H3|]. eapply Z.lt_le_trans with (m := Z.pos pl); [lia | apply Z.eq_le_incl; symmetry; exact H2].
Qed.

Lemma isnanb_is_nan : forall z, 0 <= z -> isnanb z = true -> Binary.is_nan 24 128 (of32 z) = true.
Proof.
  intros z Hz H. apply isnanb_fields in H; [|exact Hz]. destruct H as [He Hm].
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
  unfold Binary.FF2B.
  assert (Ha : exists s pl, Bits.binary_float_of_bits_aux 23 8 z = F754_nan s pl).
  { unfold Bits.binary_float_of_bits_aux, Bits.split_bits.
    assert (E1 : Zpower 2 23 = 8388608) by reflexivity.
    assert (E2 : Zpower 2 8 = 256) by reflexivity.
    rewrite E1, E2. rewrite He.
    change (256 - 1) with 255.
    cbv zeta iota beta.
    destruct (z mod 8388608) as [|p|p] eqn:Em; [lia | | pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)); lia].
    eexists. eexists. reflexivity. }
  destruct Ha as [s [pl Ha]].
  generalize (Bits.binary_float_of_bits_aux_correct 23 8 eq_refl eq_refl eq_refl z).
  rewrite Ha. intro Hc. reflexivity.
Qed.

Lemma isnanb_fp32_isNaN : forall x, isnanb (bits32 x) = true <-> fp32_isNaN x.
Proof.
  intros x. split.
  - intros H. unfold fp32_isNaN. rewrite <- (of32_bits32 x).
    apply isnanb_is_nan; [pose proof (bits32_range x); lia | exact H].
  - intros H. apply nan_bits_isnanb. exact H.
Qed.
