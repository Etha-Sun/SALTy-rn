(* Per-lane equality of the AVX2 pipeline and the RVV pipeline of qu8-vprelu, stated with the lane functions
   of the unified libraries (X86Lib.X86Base for x86, VektoRvv.RvvModel for RVV).
   The two relational x86 float contracts (_mm256_mul_ps, _mm256_add_ps) are hypotheses (X.ok_mul_ps / X.ok_add_ps).
   Conditions: a, b are bytes; the multipliers, the clamp bounds are arbitrary 32-bit patterns except that the clamp
   bounds are not NaN (they are int->float conversions of int32 values in the kernels). *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm FloatLane ClampRel ClampRel2 AddMulRel AddRel.
Local Open Scope Z_scope.

(* ------------------------------------------------------------ integer helpers *)
Lemma sub_same : forall a z, X.l_sub_epi32 a (X.u32 z) = R.rv_sub32 a z.
Proof.
  intros a z. unfold X.l_sub_epi32, R.rv_sub32, X.u32, R.u32, X.M32.
  rewrite Zminus_mod_idemp_r by lia. reflexivity.
Qed.

Lemma sub_inr : forall a z, inr32 (R.rv_sub32 a z).
Proof. intros a z. unfold inr32, R.rv_sub32, R.u32. apply Z.mod_pos_bound. lia. Qed.

Lemma mul_same : forall a b, X.l_mullo_epi32 a b = R.rv_mul32 a b.
Proof. intros a b. unfold X.l_mullo_epi32, R.rv_mul32, R.u32, X.M32. reflexivity. Qed.

Lemma mul_inr : forall a b, inr32 (R.rv_mul32 a b).
Proof. intros a b. unfold inr32, R.rv_mul32, R.u32. apply Z.mod_pos_bound. lia. Qed.

Lemma pk4_bytes : forall x, inr32 x -> X.pk4 (X.byte x 0) (X.byte x 1) (X.byte x 2) (X.byte x 3) = x.
Proof.
  intros x [H1 H2]. unfold X.pk4, X.byte.
  change (256 ^ 0) with 1. change (256 ^ 1) with 256. change (256 ^ 2) with 65536. change (256 ^ 3) with 16777216.
  rewrite !Z.mod_mod by lia.
  rewrite Z.div_1_r.
  assert (Hx : x = x mod 256 + 256 * ((x / 256) mod 256) + 65536 * ((x / 65536) mod 256) + 16777216 * ((x / 16777216) mod 256)).
  { pose proof (Z.div_mod x 256 ltac:(lia)) as D1.
    pose proof (Z.div_mod (x / 256) 256 ltac:(lia)) as D2.
    pose proof (Z.div_mod (x / 65536) 256 ltac:(lia)) as D3.
    assert (E1 : x / 65536 = x / 256 / 256) by (rewrite Z.div_div by lia; reflexivity).
    assert (E2 : x / 16777216 = x / 65536 / 256) by (rewrite Z.div_div by lia; reflexivity).
    assert (Hq : x / 16777216 / 256 = 0) by (apply Z.div_small; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (Z.div_mod (x / 16777216) 256 ltac:(lia)) as D4. rewrite Hq in D4.
    rewrite E2 in *. rewrite E1 in *. nia. }
  lia.
Qed.

Lemma blend_epi8_zero : forall a b, inr32 a -> inr32 b -> X.l_blendv_epi8 a b 0 = a.
Proof.
  intros a b Ha Hb. unfold X.l_blendv_epi8. rewrite !Z.bits_0. simpl. apply pk4_bytes; assumption.
Qed.

Lemma blend_epi8_ones : forall a b, inr32 a -> inr32 b -> X.l_blendv_epi8 a b 4294967295 = b.
Proof.
  intros a b Ha Hb. unfold X.l_blendv_epi8.
  assert (T7 : Z.testbit 4294967295 7 = true) by reflexivity.
  assert (T15 : Z.testbit 4294967295 15 = true) by reflexivity.
  assert (T23 : Z.testbit 4294967295 23 = true) by reflexivity.
  assert (T31 : Z.testbit 4294967295 31 = true) by reflexivity.
  rewrite T7, T15, T23, T31. apply pk4_bytes; assumption.
Qed.

Lemma blend_ps_cases : forall a b, X.l_blendv_ps a b 0 = a /\ X.l_blendv_ps a b 4294967295 = b.
Proof. intros a b. unfold X.l_blendv_ps. rewrite Z.bits_0. split; [reflexivity|]. assert (T : Z.testbit 4294967295 31 = true) by reflexivity. rewrite T. reflexivity. Qed.

Lemma cvt_same : forall a, inr32 a -> X.l_cvtepi32_ps a = R.rv_fcvt_f_x a.
Proof.
  intros a Ha. unfold X.l_cvtepi32_ps, R.rv_fcvt_f_x. rewrite (s32_same a Ha). reflexivity.
Qed.

(* ------------------------------------------------------------ final saturation *)
Lemma s16_u16 : forall y, -32768 <= y < 32768 -> R.s16 (R.u16 y) = y.
Proof.
  intros y H. unfold R.s16, R.u16. rewrite Z.mod_mod by lia.
  destruct (Z_le_dec 0 y) as [P|P].
  - rewrite (Z.mod_small y 65536) by lia. destruct (y <? 32768) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
  - assert (E : y mod 65536 = y + 65536).
    { rewrite <- (Z.mod_add y 1 65536) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (y + 65536 <? 32768) eqn:E2; [apply Z.ltb_lt in E2; lia | lia].
Qed.

Definition u8sat (v : Z) : Z := Z.max 0 (Z.min 255 (R.s32 v)).

(* x86: _mm_packs_epi32 (saturate to int16) followed by _mm_packus_epi16 (saturate the int16 to uint8), one lane *)
Definition x86_pack_u8 (v : Z) : Z := Z.max 0 (Z.min 255 (X.sat16 (X.s32 v))).

(* RVV: vnclip.wx (i32 -> i16, shift 0), vmax.vx 0 (i16), vnclipu.wx (u16 -> u8, shift 0) *)
Definition rv_pack_u8 (v : Z) : Z :=
  R.rv_clipu16_8 (R.u16 (Z.max (R.s16 (R.rv_nclip32_16 v)) (R.s16 0))) 0 0.

Lemma x86_pack_u8_eq : forall v, inr32 v -> x86_pack_u8 v = u8sat v.
Proof.
  intros v Hv. unfold x86_pack_u8, u8sat, X.sat16, X.s32, R.s32. cbv zeta. rewrite (Z.mod_small v 4294967296) by (unfold inr32 in Hv; lia).
  destruct (v <? 2147483648) eqn:E.
  - apply Z.ltb_lt in E. lia.
  - apply Z.ltb_ge in E. unfold inr32 in Hv. unfold X.M32. lia.
Qed.

Lemma rv_pack_u8_eq : forall v, inr32 v -> rv_pack_u8 v = u8sat v.
Proof.
  intros v Hv. unfold rv_pack_u8, R.rv_clipu16_8, R.rv_nclip32_16, R.clampZ, u8sat.
  rewrite R.rv_round_zero.
  assert (Hs : forall y, -32768 <= y < 32768 -> R.s16 (R.u16 y) = y) by exact s16_u16.
  set (x := R.s32 v).
  assert (Hc : -32768 <= Z.max (-32768) (Z.min 32767 x) < 32768) by lia.
  rewrite (Hs _ Hc).
  assert (E0 : R.s16 0 = 0) by reflexivity. rewrite E0.
  set (m := Z.max (Z.max (-32768) (Z.min 32767 x)) 0).
  assert (Hm : 0 <= m < 32768) by (subst m; lia).
  assert (H16 : R.u16 (R.u16 m) = m) by (unfold R.u16; rewrite Z.mod_mod by lia; apply Z.mod_small; lia).
  rewrite H16.
  assert (H8 : R.u8 (Z.max 0 (Z.min 255 m)) = Z.max 0 (Z.min 255 m)) by (unfold R.u8; apply Z.mod_small; lia).
  rewrite H8. subst m. lia.
Qed.
