(* Link between the lane function the NEON QCP contracts are stated with (NeonScalar.nlane, a composition of the named
   scalar instruction functions) and the per-lane model of the proven neon_run (NeonBlocks.neon_lane), under the
   range facts of the kernel contract.  Then the kernel postcondition nl_vadd equals neon_run's output. *)
Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Import LaneBase LaneLemmas NeonLists NeonScalar NeonArrays ElemBridge NeonBlocks NeonRun.
Import ListNotations.
Open Scope Z_scope.

Definition i8z (x : Z) : Prop := -128 <= x <= 127.

Lemma nlane_neon_lane : forall azp bzp bias am bm sh ozp omin omax a b,
  i8z azp -> i8z bzp -> i8z omin -> i8z omax -> i8z a -> i8z b ->
  -2147483648 <= am <= 2147483647 -> -2147483648 <= bm <= 2147483647 -> -2147483647 <= sh <= 2147483647 ->
  -32768 <= ozp <= 32767 ->
  nlane azp bzp am bm sh ozp omin omax a b =
  neon_lane {| p_azp := azp; p_bzp := bzp; p_bias := bias; p_am := am; p_bm := bm; p_shift := sh;
               p_ozp := ozp; p_omin := omin; p_omax := omax |} a b.
Proof.
  intros azp bzp bias am bm sh ozp omin omax a b Ha1 Ha2 Ha3 Ha4 Ha5 Ha6 Hm1 Hm2 Hs Hz.
  unfold i8z in *.
  unfold nlane, neon_lane; simpl.
  unfold nl_smin, nl_smax, nl_qmovn16, nl_qadd16, nl_qmovn32, nl_rshl, nl_mla, nl_mul, nl_subl.
  assert (E8 : forall x, -128 <= x <= 127 -> swrap 8 x = x) by (intros x H; apply swrap_id; [lia | simpl; lia]).
  assert (E32 : forall x, -2147483648 <= x <= 2147483647 -> swrap 32 x = x) by (intros x H; apply swrap_id; [lia | simpl; lia]).
  assert (E16 : forall x, -32768 <= x <= 32767 -> swrap 16 x = x) by (intros x H; apply swrap_id; [lia | simpl; lia]).
  rewrite (E8 a), (E8 b), (E8 azp), (E8 bzp), (E8 omin), (E8 omax) by lia.
  rewrite (E32 am), (E32 bm) by lia.
  rewrite (E32 (- sh)) by lia.
  rewrite (E16 ozp) by lia.
  reflexivity.
Qed.

Lemma map2_length : forall (f : Z -> Z -> Z) a b, length (map2 f a b) = Nat.min (length a) (length b).
Proof. intros f a. induction a as [|x a IH]; intros [|y b]; simpl; auto. Qed.

Lemma map2_nth : forall (f : Z -> Z -> Z) a b n, (n < length a)%nat -> (n < length b)%nat ->
  nth n (map2 f a b) 0 = f (nth n a 0) (nth n b 0).
Proof.
  intros f a. induction a as [|x a IH]; intros [|y b] n Ha Hb; simpl in *; try lia.
  destruct n; simpl; [reflexivity | apply IH; lia].
Qed.

Lemma nl_vadd_firstn : forall azp bzp bias am bm sh ozp omin omax (A B : list Z) n,
  i8z azp -> i8z bzp -> i8z omin -> i8z omax ->
  -2147483648 <= am <= 2147483647 -> -2147483648 <= bm <= 2147483647 -> -2147483647 <= sh <= 2147483647 ->
  -32768 <= ozp <= 32767 ->
  0 <= n -> n <= Zlength A -> n <= Zlength B ->
  (forall i, 0 <= i < n -> i8z (Znth i A 0)) -> (forall i, 0 <= i < n -> i8z (Znth i B 0)) ->
  nl_vadd azp bzp am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B) =
  firstn (Z.to_nat n) (map2 (neon_lane {| p_azp := azp; p_bzp := bzp; p_bias := bias; p_am := am; p_bm := bm; p_shift := sh;
                                         p_ozp := ozp; p_omin := omin; p_omax := omax |}) A B).
Proof.
  intros azp bzp bias am bm sh ozp omin omax A B n H1 H2 H3 H4 H5 H6 H7 H8 Hn HA HB FA FB.
  assert (HSA : Zlength (sublist 0 n A) = n) by (rewrite Zlength_sublist by lia; lia).
  assert (HSB : Zlength (sublist 0 n B) = n) by (rewrite Zlength_sublist by lia; lia).
  rewrite Zlength_correct in HA, HB.
  apply (list_eq_ext _ _ 0). split.
  - rewrite nl_vadd_length, HSA, HSB. rewrite Zlength_correct, length_firstn, map2_length. lia.
  - intros i Hi. rewrite nl_vadd_length, HSA, HSB in Hi.
    rewrite nl_vadd_nth by (rewrite ?HSA, ?HSB; lia).
    rewrite !Znth_sublist0 by lia.
    unfold Znth at 3.
    rewrite nth_firstn. replace (Nat.ltb (Z.to_nat i) (Z.to_nat n)) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbv beta iota. rewrite map2_nth by lia.
    change (nth (Z.to_nat i) A 0) with (Znth i A 0). change (nth (Z.to_nat i) B 0) with (Znth i B 0).
    apply nlane_neon_lane; try assumption.
  all: first [ (apply FA; lia) | (apply FB; lia) | lia ].
Qed.

Lemma forall_i8_firstn : forall (A : list Z) m,
  (forall i, 0 <= i < Z.of_nat m -> i8z (Znth i A 0)) -> (m <= length A)%nat ->
  Forall NeonBlocks.i8 (firstn m A).
Proof.
  intros A m H Hm. apply Forall_forall. intros x Hx.
  destruct (In_nth _ _ 0 Hx) as [i [Hi Hx2]].
  rewrite length_firstn in Hi.
  assert (Him : (i < m)%nat) by lia.
  assert (Hv : 0 <= Z.of_nat i < Z.of_nat m) by lia.
  pose proof (H _ Hv) as Hh. unfold Znth in Hh. rewrite Nat2Z.id in Hh.
  rewrite nth_firstn in Hx2 by lia.
  subst x. exact Hh.
Qed.

Theorem kernel_post_eq_neon_run : forall azp bzp bias am bm sh ozp omin omax (A B : list Z) n kk,
  i8z azp -> i8z bzp -> i8z omin -> i8z omax ->
  -2147483648 <= am <= 2147483647 -> -2147483648 <= bm <= 2147483647 -> -2147483647 <= sh <= 2147483647 ->
  -32768 <= ozp <= 32767 ->
  0 < n -> Zlength A = 8 * kk -> Zlength B = 8 * kk -> n <= 8 * kk -> 8 * kk < n + 8 ->
  (forall i, 0 <= i < 8 * kk -> i8z (Znth i A 0)) -> (forall i, 0 <= i < 8 * kk -> i8z (Znth i B 0)) ->
  nl_vadd azp bzp am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B) =
  neon_run {| p_azp := azp; p_bzp := bzp; p_bias := bias; p_am := am; p_bm := bm; p_shift := sh;
              p_ozp := ozp; p_omin := omin; p_omax := omax |} (Z.to_nat n) (Z.to_nat n) A B.
Proof.
  intros azp bzp bias am bm sh ozp omin omax A B n kk H1 H2 H3 H4 H5 H6 H7 H8 Hn HA HB Hn1 Hn2 FA FB.
  assert (Hr : nround8 (Z.to_nat n) = Z.to_nat (8 * kk)).
  { unfold nround8.
    assert (E : ((Z.to_nat n + 7) / 8 = Z.to_nat kk)%nat).
    { symmetry. apply Nat.div_unique with (r := (Z.to_nat n + 7 - 8 * Z.to_nat kk)%nat); lia. }
    rewrite E. lia. }
  assert (LA : length A = Z.to_nat (8 * kk)) by (rewrite Zlength_correct in HA; lia).
  assert (LB : length B = Z.to_nat (8 * kk)) by (rewrite Zlength_correct in HB; lia).
  rewrite neon_run_lanes.
  - apply nl_vadd_firstn; try assumption; try lia.
    + intros i Hi. apply FA. lia.
    + intros i Hi. apply FB. lia.
  - lia.
  - rewrite Hr, LA. lia.
  - rewrite Hr, LB. lia.
  - rewrite Hr. apply forall_i8_firstn; [intros i Hi; apply FA; lia | lia].
  - rewrite Hr. apply forall_i8_firstn; [intros i Hi; apply FB; lia | lia].
Qed.
