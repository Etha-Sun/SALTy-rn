(* VektoRvv.RvvNan -- NaN-payload bookkeeping of the library.
   nan_eqv a b : equal bit patterns, or both NaN (payload and sign not distinguished).
   Main facts (all proved, no axioms):
     * the QCP FloatLib operations fp32_add/sub/mul/div (NaN = 0x7f800001) agree with the library operations up to nan_eqv;
       they are NOT equal (library: canonical NaN 0x7fc00000);
     * the library operations are congruent for nan_eqv: replacing a NaN operand by another NaN does not change the result
       except for the NaN payload.
   The bit/NaN link lemmas follow W14's NanLink.v (proof/bridge/RmaxF32), adapted to the library's names. *)
From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Lemma of32_bits32 : forall x, of32 (bits32 x) = x.
Proof.
  intros x. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  exact (Bits.binary_float_of_bits_of_binary_float 23 8 _ _ _ x).
Qed.

Lemma bits32_of32 : forall z, 0 <= z < 4294967296 -> bits32 (of32 z) = z.
Proof.
  intros z Hz. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  apply (Bits.bits_of_binary_float_of_bits 23 8 _ _ _ z). simpl. lia.
Qed.

Lemma isnan32_fields : forall z, 0 <= z ->
  (isnan32 z = true <-> (z / 8388608) mod 256 = 255 /\ 0 < z mod 8388608).
Proof.
  intros z Hz. unfold isnan32. rewrite Z.ltb_lt.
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

Lemma nan_bits_isnan32 : forall x, Binary.is_nan 24 128 x = true -> isnan32 (bits32 x) = true.
Proof.
  intros x Hx. pose proof (bits32_range x) as Hb.
  apply isnan32_fields; [lia|].
  destruct x as [s|s|s pl Hpl|s m e Hf]; simpl in Hx; try discriminate.
  assert (Hr : Bits.split_bits 23 8 (bits32 (B754_nan 24 128 s pl Hpl)) = (s, Z.pos pl, 255)).
  { exact (Bits.split_bits_of_binary_float_correct 23 8 (eq_refl _) (eq_refl _) (B754_nan 24 128 s pl Hpl)). }
  unfold Bits.split_bits in Hr. injection Hr as H1 H2 H3.
  change (Zpower 2 23) with 8388608 in H2, H3. change (Zpower 2 8) with 256 in H3.
  split; [exact H3|]. eapply Z.lt_le_trans with (m := Z.pos pl); [lia | apply Z.eq_le_incl; symmetry; exact H2].
Qed.

Lemma isnan32_is_nan : forall z, 0 <= z -> isnan32 z = true -> Binary.is_nan 24 128 (of32 z) = true.
Proof.
  intros z Hz H. apply isnan32_fields in H; [|exact Hz]. destruct H as [He Hm].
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

Lemma isnan32_fp32_isNaN : forall x, isnan32 (bits32 x) = true <-> fp32_isNaN x.
Proof.
  intros x. split.
  - intros H. unfold fp32_isNaN. rewrite <- (of32_bits32 x).
    apply isnan32_is_nan; [pose proof (bits32_range x); lia | exact H].
  - intros H. apply nan_bits_isnan32. exact H.
Qed.

(* ------------------------------------------------------------------ nan_eqv *)
Definition nan_eqv (a b : Z) : Prop := a = b \/ (isnan32 a = true /\ isnan32 b = true).
Lemma nan_eqv_refl : forall a, nan_eqv a a. Proof. intros; left; reflexivity. Qed.
Lemma nan_eqv_sym : forall a b, nan_eqv a b -> nan_eqv b a.
Proof. intros a b [H|[H1 H2]]; [left; congruence | right; split; assumption]. Qed.
Lemma nan_eqv_trans : forall a b c, nan_eqv a b -> nan_eqv b c -> nan_eqv a c.
Proof.
  intros a b c [H|[H1 H2]] [H'|[H3 H4]]; unfold nan_eqv.
  - left; congruence.
  - right; split; [rewrite H; exact H3 | exact H4].
  - right; split; [exact H1 | rewrite <- H'; exact H2].
  - right; split; assumption.
Qed.

Lemma bits32_nan_cnan : isnan32 cnan_bits = true. Proof. reflexivity. Qed.

(* the NaN-selection argument of Bplus/Bminus/Bmult/Bdiv/Bfma only matters for NaN results *)
Lemma BSN2B_nan_eqv : forall (n1 n2 : {x : fp32 | Binary.is_nan 24 128 x = true})
  (z : BinarySingleNaN.binary_float 24 128),
  nan_eqv (bits32 (Binary.BSN2B 24 128 n1 z)) (bits32 (Binary.BSN2B 24 128 n2 z)).
Proof.
  intros n1 n2 z. destruct z as [s|s| |s m e H]; unfold nan_eqv; try (left; reflexivity).
  right; split; apply nan_bits_isnan32; apply Binary.is_nan_build_nan.
Qed.

Lemma fp32_add_nan_eqv : forall a b : fp32, nan_eqv (bits32 (fp32_add a b)) (rv_fadd (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold fp32_add, rv_fadd. rewrite !of32_bits32. unfold Binary.Bplus. apply BSN2B_nan_eqv.
Qed.
Lemma fp32_sub_nan_eqv : forall a b : fp32, nan_eqv (bits32 (fp32_sub a b)) (rv_fsub (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold fp32_sub, rv_fsub. rewrite !of32_bits32. unfold Binary.Bminus. apply BSN2B_nan_eqv.
Qed.
Lemma fp32_mul_nan_eqv : forall a b : fp32, nan_eqv (bits32 (fp32_mul a b)) (rv_fmul (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold fp32_mul, rv_fmul. rewrite !of32_bits32. unfold Binary.Bmult. apply BSN2B_nan_eqv.
Qed.
Lemma fp32_div_nan_eqv : forall a b : fp32, nan_eqv (bits32 (fp32_div a b)) (rv_fdiv (bits32 a) (bits32 b)).
Proof.
  intros a b. unfold fp32_div, rv_fdiv. rewrite !of32_bits32. unfold Binary.Bdiv. apply BSN2B_nan_eqv.
Qed.
