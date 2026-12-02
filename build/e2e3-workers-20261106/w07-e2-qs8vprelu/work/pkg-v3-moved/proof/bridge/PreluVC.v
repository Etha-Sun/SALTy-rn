(* Pure facts used by the hand-written parts of the loop-invariant / return verification conditions of the
   RVV kernel (sublist / vse8_res bookkeeping, the per-lane chain lifted to prelu_list, fp32_eq on the magic constant). *)
From Coq Require Import ZArith Reals List Lia Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From AUXLib Require Import ListLib int_auto Axioms Feq Idents.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluCore PreluSpec PreluChain.
From RvvContracts Require Import RvvLanes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp32_eq_refl : forall x : fp32, fp_is_nan x = false -> fp32_eq x x.
Proof.
  intros x H. unfold fp32_eq, fp32_compare.
  destruct x as [s|s|s p P|s m e Hh]; unfold fp_is_nan in H; simpl in H; try discriminate.
  - unfold Binary.Bcompare, BinarySingleNaN.Bcompare; cbn. destruct s; reflexivity.
  - unfold Binary.Bcompare, BinarySingleNaN.Bcompare; cbn. destruct s; reflexivity.
  - rewrite (Binary.Bcompare_correct 24 128 (Binary.B754_finite 24 128 s m e Hh) (Binary.B754_finite 24 128 s m e Hh) eq_refl eq_refl). rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Lemma Z_to_fp32_eq : forall z, fp32_eq (Z_to_fp32 z) (fp32_of_Z z).
Proof. intro z. unfold Z_to_fp32. apply fp32_eq_refl, fp32_of_Z_not_nan. Qed.

Lemma magic_fp32_eq : fp32_eq (fp32_of_real (12582912.0)%R) (fp32_of_bits 1262485504).
Proof.
  rewrite magic_real. unfold magic. apply fp32_eq_refl. vm_compute. reflexivity.
Qed.

Lemma magic_eq_of_real : fp32_of_real (12582912.0)%R = magic.
Proof. exact magic_real. Qed.

Lemma sublist_suffix : forall (X : list Z) k0 bp r n,
  Zlength X = bp -> 0 <= k0 -> k0 <= bp -> n = bp - k0 -> 0 <= r <= n ->
  sublist r n (sublist k0 bp X) = sublist (k0 + r) bp X.
Proof.
  intros X k0 bp r n HX Hk Hb Hn Hr.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intro i. rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). intro Hi.
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma sublist_prefix_join : forall (X : list Z) k0 bp r,
  Zlength X = bp -> 0 <= k0 -> k0 <= bp -> 0 <= r <= bp - k0 ->
  sublist 0 k0 X ++ sublist 0 r (sublist k0 bp X) = sublist 0 (k0 + r) X.
Proof.
  intros X k0 bp r HX Hk Hb Hr.
  assert (E : sublist 0 r (sublist k0 bp X) = sublist k0 (k0 + r) X).
  { apply (proj2 (list_eq_ext _ _ 0)). split.
    - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
    - intro i. rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). intro Hi.
      rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
      rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
      rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
      f_equal. lia. }
  rewrite E. symmetry. apply sublist_split; lia.
Qed.

Lemma vse8_res_head : forall n m (V W : list Z),
  0 <= n -> n <= Zlength V ->
  sublist 0 n (vse8_res n m V W) = sublist 0 n V.
Proof.
  intros n m V W Hn HV. unfold vse8_res.
  rewrite sublist_split_app_l by (try rewrite Zlength_sublist; lia).
  apply sublist_self. rewrite Zlength_sublist; lia.
Qed.

Lemma vse8_res_Zlength : forall n m (V W : list Z),
  0 <= n -> n <= m -> n <= Zlength V -> m <= Zlength W ->
  Zlength (vse8_res n m V W) = m.
Proof.
  intros n m V W Hn Hm HV HW. unfold vse8_res.
  rewrite Zlength_app, !Zlength_sublist by lia. lia.
Qed.

Lemma vse8_res_tail : forall n m (V W : list Z),
  0 <= n -> n <= m -> n <= Zlength V -> Zlength W = m ->
  sublist n m (vse8_res n m V W) = sublist n m W.
Proof.
  intros n m V W Hn Hm HV HW. unfold vse8_res.
  assert (L : Zlength (sublist 0 n V) = n) by (rewrite Zlength_sublist; lia).
  rewrite (sublist_split_app_r n m n) by lia.
  rewrite Z.sub_diag. apply sublist_self. rewrite Zlength_sublist; lia.
Qed.

Lemma prefix_step : forall zpa zpb zpo pm nm mn mx (A B V : list Z) k0 n,
  Zlength A = Zlength B -> 0 <= k0 -> 0 <= n -> k0 + n <= Zlength A -> n <= Zlength V ->
  (forall j, 0 <= j < n -> Znth j V 0 = prelu_elem zpa zpb zpo pm nm mn mx (Znth (k0 + j) A 0) (Znth (k0 + j) B 0)) ->
  prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k0 A) (sublist 0 k0 B) ++ sublist 0 n V =
  prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (k0 + n) A) (sublist 0 (k0 + n) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B V k0 n HAB Hk Hn Hkn HV Hlane.
  assert (HL1 : Zlength (sublist 0 k0 A) = k0) by (rewrite Zlength_sublist; lia).
  assert (HL2 : Zlength (sublist 0 k0 B) = k0) by (rewrite Zlength_sublist; lia).
  assert (HL3 : Zlength (sublist 0 (k0 + n) A) = k0 + n) by (rewrite Zlength_sublist; lia).
  assert (HL4 : Zlength (sublist 0 (k0 + n) B) = k0 + n) by (rewrite Zlength_sublist; lia).
  assert (HP : Zlength (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k0 A) (sublist 0 k0 B)) = k0)
    by (rewrite Zlength_prelu_list by lia; lia).
  assert (HS : Zlength (sublist 0 n V) = n) by (rewrite Zlength_sublist; lia).
  apply prelu_list_ext; try lia.
  - rewrite Zlength_app, HP, HS. lia.
  - intros j Hj. rewrite HL3 in Hj.
    destruct (Z_lt_ge_dec j k0) as [Lt | Ge].
    + rewrite app_Znth1 by lia.
      rewrite Znth_prelu_list by lia.
      rewrite !Znth_sublist0 by lia. reflexivity.
    + rewrite app_Znth2 by lia. rewrite HP.
      rewrite Znth_sublist0 by lia. rewrite Hlane by lia.
      rewrite !Znth_sublist0 by lia. f_equal; f_equal; f_equal; lia.
Qed.

Lemma magic_eq_of_Q2R : fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}) = magic.
Proof. exact magic_real. Qed.

Lemma magic_fp32_eq_Q2R : fp32_eq (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) (fp32_of_bits 1262485504).
Proof. exact magic_fp32_eq. Qed.

Lemma sublist_end_nil : forall (X : list Z) n, Zlength X = n -> sublist n n X = nil.
Proof.
  intros X n H. pose proof (Zlength_nonneg X) as HX.
  assert (L : Zlength (sublist n n X) = 0) by (rewrite Zlength_sublist; lia).
  destruct (sublist n n X) as [|a l] eqn:E; [reflexivity|].
  rewrite Zlength_cons in L. pose proof (Zlength_nonneg l). lia.
Qed.
