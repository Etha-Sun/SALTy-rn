(* HVX K helper, part 7: the 64-bit slots of the 8x8 step.  Q6_W_vshuff_VVR(splat(hi), splat(lo), 4) puts lo (little endian) at bytes 0..3 and
   hi at bytes 4..7 of its low half, so vstu of 8 bytes writes the 8 little-endian bytes of the 64-bit word read by unaligned_load_u64. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3 PackwHvxK4 PackwHvxK5.
Local Open Scope Z_scope.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.

Lemma le_word_aux_digit : forall k (T : list Z) i t, (t < k)%nat ->
  (le_word_aux T i k / 256 ^ Z.of_nat t) mod 256 = Znth (i + Z.of_nat t) T 0 mod 256.
Proof.
  induction k as [|k IH]; intros T i t Hl; [ lia | ].
  cbn [le_word_aux].
  destruct t as [|t'].
  - cbn [Z.of_nat]. rewrite Z.pow_0_r, Z.div_1_r. replace (i + 0) with i by lia.
    replace (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) with (Znth i T 0 mod 256 + (le_word_aux T (i + 1) k) * 256) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
  - assert (Hp : 256 ^ Z.of_nat (S t') = 256 * 256 ^ Z.of_nat t').
    { rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. ring. }
    rewrite Hp.
    assert (Hd : (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) / (256 * 256 ^ Z.of_nat t') = le_word_aux T (i + 1) k / 256 ^ Z.of_nat t').
    { rewrite <- Z.div_div by (first [ lia | apply Z.pow_pos_nonneg; lia ]).
      replace (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) with (Znth i T 0 mod 256 + (le_word_aux T (i + 1) k) * 256) by ring.
      rewrite Z.div_add by lia.
      assert (Hz : Znth i T 0 mod 256 / 256 = 0) by (apply Z.div_small; apply Z.mod_pos_bound; lia).
      rewrite Hz. reflexivity. }
    rewrite Hd.
    rewrite (IH T (i + 1) t' ltac:(lia)).
    replace (i + 1 + Z.of_nat t') with (i + Z.of_nat (S t')) by (rewrite Nat2Z.inj_succ; lia).
    reflexivity.
Qed.

Lemma le_word_digit : forall (T : list Z) i n t, 0 <= t < n ->
  (le_word T i n / 256 ^ t) mod 256 = Znth (i + t) T 0 mod 256.
Proof.
  intros T i n t Ht. unfold le_word.
  pose proof (le_word_aux_digit (Z.to_nat n) T i (Z.to_nat t) ltac:(lia)) as H.
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Lemma byte_lo_gen : forall w p m, 0 < p -> M32 = p * (256 * m) -> ((w mod M32) / p) mod 256 = (w / p) mod 256.
Proof.
  intros w p m Hp HM.
  assert (HM0 : 0 < M32) by (unfold M32; lia).
  pose proof (Z.div_mod w M32 ltac:(lia)) as DM.
  set (q := w / M32) in *. set (r := w mod M32) in *.
  assert (Hw : w = (256 * (m * q)) * p + r) by (rewrite DM at 1; rewrite HM; ring).
  assert (Hd : w / p = 256 * (m * q) + r / p).
  { rewrite Hw at 1. rewrite Z.div_add_l by lia. reflexivity. }
  rewrite Hd. replace (256 * (m * q) + r / p) with (r / p + (m * q) * 256) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma byte_lo_t : forall w t, 0 <= t < 4 -> ((w mod M32) / 256 ^ t) mod 256 = (w / 256 ^ t) mod 256.
Proof.
  intros w t Ht.
  destruct (Z.eq_dec t 0) as [->|N0].
  - apply (byte_lo_gen w 1 (256 * 256 * 256)); [ lia | reflexivity ].
  - destruct (Z.eq_dec t 1) as [->|N1].
    + apply (byte_lo_gen w 256 (256 * 256)); [ lia | reflexivity ].
    + destruct (Z.eq_dec t 2) as [->|N2].
      * apply (byte_lo_gen w 65536 256); [ lia | reflexivity ].
      * assert (t = 3) by lia. subst t.
        apply (byte_lo_gen w 16777216 1); [ lia | reflexivity ].
Qed.

Lemma s32_gen : forall r p m, 0 < p -> M32 = p * (256 * m) -> ((r - M32) / p) mod 256 = (r / p) mod 256.
Proof.
  intros r p m Hp HM. rewrite HM.
  replace (r - p * (256 * m)) with (r + (- (256 * m)) * p) by ring.
  rewrite Z.div_add by lia.
  replace (r / p + - (256 * m)) with (r / p + (- m) * 256) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma pow8 : forall t, 0 <= t -> 2 ^ (8 * t) = 256 ^ t.
Proof. intros t Ht. rewrite Z.pow_mul_r by lia. reflexivity. Qed.

Lemma u32_byte_s32 : forall w t, 0 <= t < 4 -> u32_byte (signed_last_nbits w 32) t = (w / 256 ^ t) mod 256.
Proof.
  intros w t Ht. rewrite u32_byte_div by lia. rewrite pow8 by lia.
  rewrite <- (byte_lo_t w t Ht).
  unfold signed_last_nbits. change (2 ^ 32) with M32. change (2 ^ (32 - 1)) with 2147483648.
  destruct (Coqlib.zlt (w mod M32) 2147483648).
  - reflexivity.
  - destruct (Z.eq_dec t 0) as [->|N0].
    + apply (s32_gen _ 1 (256 * 256 * 256)); [ lia | reflexivity ].
    + destruct (Z.eq_dec t 1) as [->|N1].
      * apply (s32_gen _ 256 (256 * 256)); [ lia | reflexivity ].
      * destruct (Z.eq_dec t 2) as [->|N2].
        -- apply (s32_gen _ 65536 256); [ lia | reflexivity ].
        -- assert (t = 3) by lia. subst t. apply (s32_gen _ 16777216 1); [ lia | reflexivity ].
Qed.

Lemma u32_byte_s32_hi : forall v t, 0 <= v -> 0 <= t < 4 -> u32_byte (signed_last_nbits (Z.shiftr v 32) 32) t = (v / 256 ^ (4 + t)) mod 256.
Proof.
  intros v t Hv Ht. rewrite u32_byte_s32 by lia.
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_div by (first [ apply Z.pow_pos_nonneg; lia | lia ]).
  replace (2 ^ 32 * 256 ^ t) with (256 ^ (4 + t)); [ reflexivity | ].
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma digit_byte : forall T i v t, bytes_ok T -> 0 <= i -> i + 8 <= Zlength T -> v = le_word T i 8 -> 0 <= t < 8 ->
  (v / 256 ^ t) mod 256 = Znth (i + t) T 0.
Proof.
  intros T i v t HT Hi Hl Hv Ht. subst v. rewrite le_word_digit by lia.
  pose proof (bytes_znth T (i + t) HT). apply Z.mod_small. lia.
Qed.

Lemma Zlength_hvx_vsplat : forall x, Zlength (hvx_vsplat x) = 128.
Proof. intros. unfold hvx_vsplat. apply Zlength_hgen. lia. Qed.

Lemma vshuff4_fst : forall a b k, 0 <= k < 128 -> Znth k (fst (hvx_vshuff a b 4)) 0 = if Z.land k 4 =? 0 then Znth k b 0 else Znth (k - 4) a 0.
Proof.
  intros a b k Hk.
  assert (E : hvx_vshuff a b 4 = hvx_vshuff_stage 4 (b, a)) by (vm_compute Z.land; reflexivity).
  rewrite E. unfold hvx_vshuff_stage. cbn [fst snd]. rewrite Znth_hgen by lia. reflexivity.
Qed.

Lemma land4_lo : forall k, 0 <= k < 4 -> Z.land k 4 = 0.
Proof. intros k Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3) as H by lia. destruct H as [-> | [-> | [-> | ->]]]; reflexivity. Qed.

Lemma land4_hi : forall k, 4 <= k < 8 -> Z.land k 4 <> 0.
Proof. intros k Hk. assert (k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as H by lia. destruct H as [-> | [-> | [-> | ->]]]; discriminate. Qed.

Lemma vstu8_le : forall T i v, bytes_ok T -> 0 <= i -> i + 8 <= Zlength T -> v = le_word T i 8 ->
  hvx_vstu_bytes 8 (hvx_loW (hvx_vshuffW (hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) (hvx_vsplat (signed_last_nbits v 32)) 4)) = sublist i (i + 8) T.
Proof.
  intros T i v HT Hi Hl Hv.
  assert (Hv0 : 0 <= v) by (rewrite Hv; apply le_word_range; lia).
  pose proof (Zlength_hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) as Lh.
  pose proof (Zlength_hvx_vsplat (signed_last_nbits v 32)) as Ll.
  assert (LV : Zlength (hvx_loW (hvx_vshuffW (hvx_vsplat (signed_last_nbits (Z.shiftr v 32) 32)) (hvx_vsplat (signed_last_nbits v 32)) 4)) = 128)
    by (apply Zlength_loW_vshuffW; assumption).
  apply list_ext_Znth.
  - unfold hvx_vstu_bytes. rewrite (Zlength_sublist 0 8 _ ltac:(split; [ lia | rewrite LV; lia ])).
    rewrite (Zlength_sublist i (i + 8) T ltac:(lia)). lia.
  - intros k Hk. unfold hvx_vstu_bytes in Hk. unfold hvx_vstu_bytes.
    rewrite (Zlength_sublist 0 8 _ ltac:(split; [ lia | rewrite LV; lia ])) in Hk.
    rewrite Znth_sublist by lia.
    rewrite Znth_sublist by lia.
    rewrite (loW_vshuffW _ _ _ Lh Ll). rewrite vshuff4_fst by lia.
    unfold hvx_vsplat.
    destruct (Z.lt_ge_cases k 4) as [H4 | H4].
    + replace (Z.land (k + 0) 4 =? 0) with true by (rewrite Z.add_0_r, (land4_lo k ltac:(lia)); reflexivity).
      rewrite Z.add_0_r. rewrite Znth_hgen by lia. rewrite (Z.mod_small k 4) by lia.
      rewrite (u32_byte_s32 v k) by lia. rewrite (digit_byte T i v k HT Hi Hl Hv ltac:(lia)). f_equal. lia.
    + replace (Z.land (k + 0) 4 =? 0) with false by (rewrite Z.add_0_r; symmetry; apply Z.eqb_neq; apply land4_hi; lia).
      rewrite Z.add_0_r. rewrite Znth_hgen by lia. rewrite (Z.mod_small (k - 4) 4) by lia.
      rewrite (u32_byte_s32_hi v (k - 4) Hv0 ltac:(lia)). replace (4 + (k - 4)) with k by lia.
      rewrite (digit_byte T i v k HT Hi Hl Hv ltac:(lia)). f_equal. lia.
Qed.
