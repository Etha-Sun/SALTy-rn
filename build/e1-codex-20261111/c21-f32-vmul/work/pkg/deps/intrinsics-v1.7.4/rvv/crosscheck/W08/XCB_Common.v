(* Cross-check worker B: helper lemmas shared by XC_W07.v and XC_W22.v (copied into each cross-check directory by mk_build_B.py).
   Only uses VektoRvv.RvvModel / VektoRvv.RvvNan; no axioms. *)
From Coq Require Import ZArith Bool Lia List.
From AUXLib Require Import ListLib.
From Flocq Require Import IEEE754.Bits IEEE754.Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
Import ListNotations.
Local Open Scope Z_scope.

(* the bit-level NaN test of the library is the Flocq test on the decoded float *)
Lemma xc_isnan32_iff : forall a, 0 <= a < 4294967296 -> isnan32 a = Binary.is_nan 24 128 (of32 a).
Proof.
  intros a Ha. destruct (isnan32 a) eqn:E.
  - symmetry. apply isnan32_is_nan; [lia|exact E].
  - destruct (Binary.is_nan 24 128 (of32 a)) eqn:F; [|reflexivity].
    exfalso. pose proof (nan_bits_isnan32 _ F) as G. rewrite bits32_of32 in G by exact Ha. congruence.
Qed.

Lemma xc_isnan32_bits : forall x : fp32, isnan32 (bits32 x) = Binary.is_nan 24 128 x.
Proof.
  intros x. rewrite (xc_isnan32_iff (bits32 x) (bits32_range x)). rewrite of32_bits32. reflexivity.
Qed.

Lemma xc_testbit31 : forall z, 0 <= z < 4294967296 -> Z.testbit z 31 = (2147483648 <=? z).
Proof.
  intros z Hz.
  assert (Hs : Z.testbit z 31 = Z.testbit (Z.shiftr z 31) 0).
  { rewrite Z.shiftr_spec by lia. reflexivity. }
  rewrite Hs. rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 31) with 2147483648 by reflexivity.
  destruct (Z_lt_ge_dec z 2147483648).
  - rewrite Z.div_small by lia. rewrite (proj2 (Z.leb_gt _ _)) by lia. reflexivity.
  - assert (z / 2147483648 = 1) by (symmetry; apply (Z.div_unique z 2147483648 1 (z - 2147483648)); lia).
    rewrite H. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Lemma xc_sign32_testbit : forall z, 0 <= z < 4294967296 -> sign32 z = Z.testbit z 31.
Proof.
  intros z Hz. rewrite (xc_testbit31 z Hz). unfold sign32. rewrite Z.mod_small by lia. reflexivity.
Qed.

(* NaN operand of vfmax/vfmin is ignored (library functions) *)
Lemma xc_nan_rv_fmax_nan_l : forall a b, isnan32 a = true -> isnan32 b = false -> rv_fmax a b = b.
Proof. intros a b Ha Hb. unfold rv_fmax. rewrite Ha, Hb. reflexivity. Qed.
Lemma xc_nan_rv_fmin_nan_l : forall a b, isnan32 a = true -> isnan32 b = false -> rv_fmin a b = b.
Proof. intros a b Ha Hb. unfold rv_fmin. rewrite Ha, Hb. reflexivity. Qed.
Lemma xc_nan_rv_fmax_nan_r : forall a b, isnan32 a = false -> isnan32 b = true -> rv_fmax a b = a.
Proof. intros a b Ha Hb. unfold rv_fmax. rewrite Ha, Hb. reflexivity. Qed.
Lemma xc_nan_rv_fmin_nan_r : forall a b, isnan32 a = false -> isnan32 b = true -> rv_fmin a b = a.
Proof. intros a b Ha Hb. unfold rv_fmin. rewrite Ha, Hb. reflexivity. Qed.

(* hence: with a non-NaN bound b, the payload of a NaN first operand is irrelevant *)
Lemma xc_nan_rv_fmax_congr_l : forall a a' b, nan_eqv a a' -> isnan32 b = false -> rv_fmax a b = rv_fmax a' b.
Proof.
  intros a a' b [E|[H1 H2]] Hb; [rewrite E; reflexivity|].
  rewrite (xc_nan_rv_fmax_nan_l a b H1 Hb), (xc_nan_rv_fmax_nan_l a' b H2 Hb). reflexivity.
Qed.
Lemma xc_nan_rv_fmin_congr_l : forall a a' b, nan_eqv a a' -> isnan32 b = false -> rv_fmin a b = rv_fmin a' b.
Proof.
  intros a a' b [E|[H1 H2]] Hb; [rewrite E; reflexivity|].
  rewrite (xc_nan_rv_fmin_nan_l a b H1 Hb), (xc_nan_rv_fmin_nan_l a' b H2 Hb). reflexivity.
Qed.

(* a non-NaN bound makes vfmax/vfmin of anything non-NaN *)
Lemma xc_nan_rv_fmax_not_nan : forall a b, isnan32 b = false -> 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> isnan32 (rv_fmax a b) = false.
Proof.
  intros a b Hb Ha Hb'. unfold rv_fmax. rewrite Hb.
  destruct (isnan32 a) eqn:E; [exact Hb|].
  destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|]; try assumption; destruct (sign32 a); assumption.
Qed.
Lemma xc_nan_rv_fmin_not_nan : forall a b, isnan32 b = false -> 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> isnan32 (rv_fmin a b) = false.
Proof.
  intros a b Hb Ha Hb'. unfold rv_fmin. rewrite Hb.
  destruct (isnan32 a) eqn:E; [exact Hb|].
  destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|]; try assumption; destruct (sign32 a); assumption.
Qed.

Lemma xc_u32_range : forall z, 0 <= u32 z < 4294967296. Proof. intros. apply u32_range. Qed.

(* membership in Zseq *)
Lemma xc_in_Zseq : forall n s x, In x (Zseq s n) -> s <= x < s + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros s x H; simpl in H; [contradiction|].
  destruct H as [H|H]; [subst; lia|].
  apply IH in H. lia.
Qed.
Lemma xc_in_vgen_idx : forall vl x, In x (Zseq 0 (Z.to_nat vl)) -> 0 <= x < Z.max 0 vl.
Proof. intros vl x H. apply xc_in_Zseq in H. lia. Qed.

Lemma xc_Znth_map : forall (f : Z -> Z) j l, Znth j (map f l) (f 0) = f (Znth j l 0).
Proof. intros. unfold Znth. apply map_nth. Qed.
