(* Small facts used by the hand-written parts of the RVV kernel verification conditions:
   float equality of the int->float clamp bounds, prelu_list over appended / sublisted inputs. *)
From Coq Require Import ZArith Reals List Lia Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From AUXLib Require Import ListLib int_auto Axioms Feq Idents.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluSpec UCharFacts MagicConst.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp32_eq_refl : forall x : fp32, Binary.is_nan 24 128 x = false -> fp32_eq x x.
Proof.
  intros x H. unfold fp32_eq, fp32_compare.
  destruct x as [s|s|s p P|s m e Hh]; simpl in H; try discriminate.
  - unfold Binary.Bcompare, BinarySingleNaN.Bcompare; cbn. destruct s; reflexivity.
  - unfold Binary.Bcompare, BinarySingleNaN.Bcompare; cbn. destruct s; reflexivity.
  - rewrite (Binary.Bcompare_correct 24 128 (Binary.B754_finite 24 128 s m e Hh) (Binary.B754_finite 24 128 s m e Hh) eq_refl eq_refl). rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Lemma Z_to_fp32_nonan : forall z, Binary.is_nan 24 128 (Z_to_fp32 z) = false.
Proof.
  intro z. unfold Z_to_fp32, fp32_of_Z, fp32_of_real, Binary.binary_normalize.
  apply Binary.is_nan_BSN2B'.
Qed.

Lemma Z_to_fp32_eq_refl : forall z, fp32_eq (Z_to_fp32 z) (Z_to_fp32 z).
Proof. intro z. apply fp32_eq_refl, Z_to_fp32_nonan. Qed.

Lemma magic_fp32_eq_Q2R : fp32_eq (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) (fp32_of_bits 1262485504).
Proof.
  replace (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}) with (12582912.0)%R by (unfold Rdefinitions.Q2R; simpl; lra).
  rewrite magic_real. unfold magic. apply fp32_eq_refl. vm_compute. reflexivity.
Qed.

Lemma prelu_list_app : forall zpa zpb zpo pm nm mn mx A1 A2 B1 B2, Zlength A1 = Zlength B1 ->
  prelu_list zpa zpb zpo pm nm mn mx (A1 ++ A2) (B1 ++ B2) =
  prelu_list zpa zpb zpo pm nm mn mx A1 B1 ++ prelu_list zpa zpb zpo pm nm mn mx A2 B2.
Proof.
  intros zpa zpb zpo pm nm mn mx A1. induction A1 as [|a A1 IH]; intros A2 [|b B1] B2 H;
    try (rewrite ?Zlength_cons, ?Zlength_nil in H; try pose proof (Zlength_nonneg B1); try pose proof (Zlength_nonneg A1); lia).
  - reflexivity.
  - cbn [app prelu_list]. rewrite IH by (rewrite ?Zlength_cons in H; lia). reflexivity.
Qed.

Lemma prelu_list_sublist_split : forall zpa zpb zpo pm nm mn mx (A B : list Z) k r, 0 <= k -> 0 <= r -> k + r <= Zlength A -> Zlength A = Zlength B ->
  prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (k + r) A) (sublist 0 (k + r) B) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k A) (sublist 0 k B) ++
  prelu_list zpa zpb zpo pm nm mn mx (sublist k (k + r) A) (sublist k (k + r) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B k r Hk Hr Hl HAB.
  rewrite (sublist_split 0 (k + r) k A) by lia. rewrite (sublist_split 0 (k + r) k B) by lia.
  apply prelu_list_app.
  assert (HkB : k <= Zlength B) by lia.
  rewrite (Zlength_sublist 0 k A) by lia. rewrite (Zlength_sublist 0 k B) by lia. reflexivity.
Qed.

Lemma preluc_list_app : forall zpa sl zpo pm nm mn mx A1 A2,
  preluc_list zpa sl zpo pm nm mn mx (A1 ++ A2) = preluc_list zpa sl zpo pm nm mn mx A1 ++ preluc_list zpa sl zpo pm nm mn mx A2.
Proof.
  intros zpa sl zpo pm nm mn mx A1. induction A1 as [|a A1 IH]; intros A2; [reflexivity|].
  cbn [app preluc_list]. rewrite IH. reflexivity.
Qed.

Lemma preluc_list_sublist_split : forall zpa sl zpo pm nm mn mx (A : list Z) k r, 0 <= k -> 0 <= r -> k + r <= Zlength A ->
  preluc_list zpa sl zpo pm nm mn mx (sublist 0 (k + r) A) =
  preluc_list zpa sl zpo pm nm mn mx (sublist 0 k A) ++ preluc_list zpa sl zpo pm nm mn mx (sublist k (k + r) A).
Proof.
  intros zpa sl zpo pm nm mn mx A k r Hk Hr Hl.
  rewrite (sublist_split 0 (k + r) k A) by lia. apply preluc_list_app.
Qed.

Lemma rpreluc_list_app : forall zpa sl zpo pm nm mn mx A1 A2,
  rpreluc_list zpa sl zpo pm nm mn mx (A1 ++ A2) = rpreluc_list zpa sl zpo pm nm mn mx A1 ++ rpreluc_list zpa sl zpo pm nm mn mx A2.
Proof.
  intros zpa sl zpo pm nm mn mx A1. induction A1 as [|a A1 IH]; intros A2; [reflexivity|].
  cbn [app rpreluc_list]. rewrite IH. reflexivity.
Qed.

Lemma rpreluc_list_sublist_split : forall zpa sl zpo pm nm mn mx (A : list Z) k r, 0 <= k -> 0 <= r -> k + r <= Zlength A ->
  rpreluc_list zpa sl zpo pm nm mn mx (sublist 0 (k + r) A) =
  rpreluc_list zpa sl zpo pm nm mn mx (sublist 0 k A) ++ rpreluc_list zpa sl zpo pm nm mn mx (sublist k (k + r) A).
Proof.
  intros zpa sl zpo pm nm mn mx A k r Hk Hr Hl.
  rewrite (sublist_split 0 (k + r) k A) by lia. apply rpreluc_list_app.
Qed.
