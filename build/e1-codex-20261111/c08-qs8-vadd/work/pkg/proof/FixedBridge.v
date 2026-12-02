(* Kernel arithmetic bridge, composed from released v1.6 functions.
   This file does not by itself prove a C function body. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.
Module N := NeonLib.
Module R := RvvModel.

Lemma rnu_formula : forall x sh, 1 <= sh ->
  R.rv_round x sh 0 = (x + 2^(sh-1)) / 2^sh.
Proof.
  intros x sh Hsh.
  assert (HP : 0 < 2^(sh-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (HE : 2^sh = 2 * 2^(sh-1)).
  { replace sh with (Z.succ (sh-1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  unfold R.rv_round, R.b2z.
  assert (E0 : (sh =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite E0.
  change (x / 2^sh + (if 2^sh <=? 2*(x mod 2^sh) then 1 else 0)
          = (x + 2^(sh-1)) / 2^sh).
  pose proof (Z.div_mod x (2^sh) ltac:(nia)) as HD.
  pose proof (Z.mod_pos_bound x (2^sh) ltac:(nia)) as HM.
  destruct (Z.leb_spec (2^sh) (2*(x mod 2^sh))).
  - apply Z.div_unique with (r := x mod 2^sh - 2^(sh-1)); [left; nia | nia].
  - apply Z.div_unique with (r := x mod 2^sh + 2^(sh-1)); [left; nia | nia].
Qed.

Lemma rounded_s32_bound : forall x sh,
  -2147483648 <= x < 2147483648 -> 1 <= sh <= 30 ->
  -2147483648 <= (x + 2^(sh-1)) / 2^sh < 2147483648.
Proof.
  intros x sh Hx Hsh.
  assert (HP : 0 < 2^(sh-1)) by (apply Z.pow_pos_nonneg; lia).
  assert (HE : 2^sh = 2 * 2^(sh-1)).
  { replace sh with (Z.succ (sh-1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  split.
  - apply Z.div_le_lower_bound; nia.
  - apply Z.div_lt_upper_bound; nia.
Qed.

Lemma clip32_matches_neon : forall acc sh,
  0 <= acc < 4294967296 -> 1 <= sh <= 30 ->
  R.rv_clip32_16 acc sh 0 = N.nl_qmovn_s32 (N.nl_rshl32 acc (-sh)).
Proof.
  intros acc sh Ha Hs.
  unfold R.rv_clip32_16, N.nl_qmovn_s32, N.nl_rshl32.
  rewrite (NeonLibFacts.s8_w8 (-sh)) by lia.
  assert (E : (0 <=? -sh) = false) by (apply Z.leb_gt; lia).
  rewrite E. replace (- - sh) with sh by ring.
  replace (- - sh - 1) with (sh-1) by ring.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small sh 32) by lia.
  rewrite rnu_formula by lia.
  unfold R.s32. rewrite (Z.mod_small acc 4294967296) by lia.
  fold (N.s32 acc).
  rewrite NeonLibFacts.s32_w32.
  - unfold R.u16, N.w16, R.clampZ, N.sat. rewrite Z.min_comm. reflexivity.
  - apply rounded_s32_bound; [apply NeonLibFacts.s32_range; lia | lia].
Qed.

Lemma clip16_matches_neon : forall a,
  0 <= a < 65536 -> R.rv_clip16_8 a 0 2 = N.nl_qmovn_s16 a.
Proof.
  intros a H. unfold R.rv_clip16_8, R.rv_round.
  change (R.u8 (R.clampZ (-128) 127 (R.s16 a)) = N.nl_qmovn_s16 a).
  unfold R.s16. rewrite (Z.mod_small a 65536) by lia.
  unfold R.u8, N.nl_qmovn_s16, N.w8, R.clampZ, N.sat, N.s16.
  rewrite Z.min_comm. reflexivity.
Qed.

Lemma saturation_add_matches_neon : forall a zp,
  0 <= a < 65536 -> -32768 <= zp < 32768 ->
  R.u16 (R.clampZ (-32768) 32767 (R.s16 a + R.s16 zp)) =
  N.nl_qadd_s16 a (N.w16 zp).
Proof.
  intros a zp Ha Hz.
  unfold N.nl_qadd_s16. rewrite NeonLibFacts.s16_w16 by lia.
  assert (E : R.s16 zp = zp).
  { change (N.s16 (N.w16 zp) = zp). apply NeonLibFacts.s16_w16. lia. }
  rewrite E. unfold R.s16. rewrite Z.mod_small by lia.
  unfold R.u16, N.w16, R.clampZ, N.sat, N.s16.
  rewrite Z.min_comm. reflexivity.
Qed.

Theorem repaired_finish_matches_neon : forall acc sh zp,
  0 <= acc < 4294967296 -> 1 <= sh <= 30 -> -32768 <= zp < 32768 ->
  R.rv_clip16_8
    (R.u16 (R.clampZ (-32768) 32767
      (R.s16 (R.rv_clip32_16 acc sh 0) + R.s16 zp))) 0 2 =
  N.nl_qmovn_s16
    (N.nl_qadd_s16 (N.nl_qmovn_s32 (N.nl_rshl32 acc (-sh))) (N.w16 zp)).
Proof.
  intros acc sh zp Ha Hs Hz.
  rewrite clip16_matches_neon by (unfold R.u16; apply Z.mod_pos_bound; lia).
  rewrite saturation_add_matches_neon by
    (try (unfold R.rv_clip32_16, R.u16; apply Z.mod_pos_bound); lia).
  rewrite clip32_matches_neon by lia. reflexivity.
Qed.

Print Assumptions rnu_formula.
Print Assumptions clip32_matches_neon.
Print Assumptions clip16_matches_neon.
Print Assumptions saturation_add_matches_neon.
Print Assumptions repaired_finish_matches_neon.

(* Integer multiply/add bit patterns; the C scalar offset range is handled by
   the generated C safety obligations, while this equality is unrestricted. *)
Definition neon_acc_bits (azp bzp am bm a b : Z) : Z :=
  N.w32 (N.w32 ((a-azp)*am) + (b-bzp)*bm).
Definition fixed_acc_bits (azp bzp am bm a b : Z) : Z :=
  R.u32 (R.u32 (R.u32 a * am + R.u32 (-azp*am-bzp*bm)) + bm*R.u32 b).

Lemma fixed_accumulator_modulo : forall azp bzp am bm a b,
  fixed_acc_bits azp bzp am bm a b = neon_acc_bits azp bzp am bm a b.
Proof.
  intros. unfold fixed_acc_bits, neon_acc_bits, R.u32, N.w32.
  repeat rewrite Z.add_mod_idemp_l by lia.
  transitivity ((a * am + (-azp*am-bzp*bm) + bm*b) mod 4294967296).
  - rewrite (Z.add_mod (a mod 4294967296 * am + (-azp*am-bzp*bm) mod 4294967296)
                       (bm*(b mod 4294967296))) by lia.
    rewrite (Z.add_mod (a*am+(-azp*am-bzp*bm)) (bm*b)) by lia.
    f_equal. f_equal.
    + rewrite Z.add_mod_idemp_r by lia.
      rewrite (Z.add_mod (a mod 4294967296 * am) (-azp*am-bzp*bm)) by lia.
      rewrite Z.mul_mod_idemp_l by lia.
      rewrite <- Z.add_mod by lia. reflexivity.
    + rewrite Z.mul_mod_idemp_r by lia. reflexivity.
  - f_equal. ring.
Qed.

Print Assumptions fixed_accumulator_modulo.
