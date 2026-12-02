(* List-level specification of the NEON qs8-vadd-minmax kernel used by the QCP contract of
   xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32:  output byte j = nlane P (A j) (B j)  (NeonScalar.nlane, the composition of the
   named scalar instruction functions).  nl_pref is the loop invariant "the first k output bytes are done". *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
Require Import LaneBase NeonLists NeonScalar.
Require Export NeonModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition nl_vadd (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
  map (fun ab => nlane azp bzp am bm sh ozp omin omax (fst ab) (snd ab)) (combine A B).

Definition nl_pref (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) (k : Z) (L : list Z) : Prop :=
  Zlength L = k /\ forall j, 0 <= j < k -> Znth j L 0 = nlane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).

Lemma nl_pref_nil : forall azp bzp am bm sh ozp omin omax A B, nl_pref azp bzp am bm sh ozp omin omax A B 0 nil.
Proof. intros. split; [reflexivity | intros j Hj; lia]. Qed.

Lemma nl_pref_app : forall azp bzp am bm sh ozp omin omax A B k L M m,
  nl_pref azp bzp am bm sh ozp omin omax A B k L -> Zlength M = m ->
  (forall j, 0 <= j < m -> Znth j M 0 = nlane azp bzp am bm sh ozp omin omax (Znth (k + j) A 0) (Znth (k + j) B 0)) ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + m) (L ++ M).
Proof.
  intros azp bzp am bm sh ozp omin omax A B k L M m [HL HJ] HM HE.
  split.
  - rewrite Zlength_app. lia.
  - intros j Hj.
    destruct (Z_lt_dec j k) as [Hlt | Hge].
    + rewrite app_Znth1 by lia. apply HJ. lia.
    + rewrite app_Znth2 by lia. rewrite HL. rewrite HE by lia.
      replace (k + (j - k)) with j by lia. reflexivity.
Qed.

Lemma nl_vadd_length : forall azp bzp am bm sh ozp omin omax A B,
  Zlength (nl_vadd azp bzp am bm sh ozp omin omax A B) = Z.min (Zlength A) (Zlength B).
Proof.
  intros. unfold nl_vadd. rewrite !Zlength_correct, length_map, length_combine. lia.
Qed.

Lemma nl_vadd_nth : forall azp bzp am bm sh ozp omin omax A B j,
  0 <= j < Zlength A -> Zlength A = Zlength B ->
  Znth j (nl_vadd azp bzp am bm sh ozp omin omax A B) 0 = nlane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).
Proof.
  intros azp bzp am bm sh ozp omin omax A B j Hj1 Hj2.
  assert (Hl : length A = length B) by (rewrite !Zlength_correct in Hj2; lia).
  unfold nl_vadd, Znth.
  rewrite Zlength_correct in Hj1.
  assert (Hn : (Z.to_nat j < length A)%nat) by lia.
  assert (Hm : (Z.to_nat j < length B)%nat) by (rewrite <- Hl; lia).
  set (f := fun ab : Z * Z => nlane azp bzp am bm sh ozp omin omax (fst ab) (snd ab)).
  rewrite (nth_indep _ 0 (f (0, 0))) by (rewrite length_map, length_combine; lia).
  rewrite map_nth. rewrite combine_nth by (rewrite !Zlength_correct in *; lia).
  simpl. reflexivity.
Qed.

Lemma nl_pref_eq : forall azp bzp am bm sh ozp omin omax A B k L,
  nl_pref azp bzp am bm sh ozp omin omax A B k L -> 0 <= k -> k <= Zlength A -> k <= Zlength B ->
  L = nl_vadd azp bzp am bm sh ozp omin omax (sublist 0 k A) (sublist 0 k B).
Proof.
  intros azp bzp am bm sh ozp omin omax A B k L [HL HJ] Hk HA HB.
  assert (HSA : Zlength (sublist 0 k A) = k) by (rewrite Zlength_sublist by lia; lia).
  assert (HSB : Zlength (sublist 0 k B) = k) by (rewrite Zlength_sublist by lia; lia).
  apply (list_eq_ext L _ 0). split.
  - rewrite nl_vadd_length, HSA, HSB. lia.
  - intros i Hi. rewrite HL in Hi.
    rewrite nl_vadd_nth by (rewrite ?HSA, ?HSB; lia).
    rewrite !Znth_sublist0 by lia.
    apply HJ. lia.
Qed.

(* ---- lemmas used by the proofs of the verification conditions (prefix extension by the stored lane groups) ---- *)
Require Import LaneLemmas.

Lemma nlane_idx : forall azp bzp am bm sh ozp omin omax A B i j i' j',
  i = j -> i' = j' ->
  nlane azp bzp am bm sh ozp omin omax (Znth i A 0) (Znth i' B 0) = nlane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j' B 0).
Proof. intros. subst. reflexivity. Qed.

Lemma nlane_i8 : forall azp bzp am bm sh ozp omin omax a b,
  -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  -128 <= nlane azp bzp am bm sh ozp omin omax a b <= 127.
Proof.
  intros. unfold nlane, nl_smin, nl_smax, nl_qmovn16, ssat. simpl. lia.
Qed.

Lemma nl_b4_u32 : forall a0 a1 a2 a3,
  (forall x, x = a0 \/ x = a1 \/ x = a2 \/ x = a3 -> -128 <= x <= 127) ->
  nl_b4 (nl_u32 a0 a1 a2 a3) = [a0; a1; a2; a3].
Proof.
  intros a0 a1 a2 a3 H.
  unfold nl_b4, nl_u32.
  change 4%nat with (length [uwrap 8 a0; uwrap 8 a1; uwrap 8 a2; uwrap 8 a3]).
  rewrite lanes_of_word_pack by (first [lia | repeat constructor; apply uwrap_bounds; lia]).
  assert (E : forall x, -128 <= x <= 127 -> sgn 8 (uwrap 8 x) = x).
  { intros x Hx. unfold sgn. rewrite swrap_uwrap by lia. apply swrap_id; [lia | simpl; lia]. }
  simpl. rewrite !E by (apply H; auto). reflexivity.
Qed.

Lemma nl_b2_u16 : forall a0 a1,
  (forall x, x = a0 \/ x = a1 -> -128 <= x <= 127) ->
  nl_b2 (nl_u16 a0 a1) = [a0; a1].
Proof.
  intros a0 a1 H.
  unfold nl_b2, nl_u16.
  change 2%nat with (length [uwrap 8 a0; uwrap 8 a1]).
  rewrite lanes_of_word_pack by (first [lia | repeat constructor; apply uwrap_bounds; lia]).
  assert (E : forall x, -128 <= x <= 127 -> sgn 8 (uwrap 8 x) = x).
  { intros x Hx. unfold sgn. rewrite swrap_uwrap by lia. apply swrap_id; [lia | simpl; lia]. }
  simpl. rewrite !E by (apply H; auto). reflexivity.
Qed.

Ltac finlane := unfold nl_l1, nl_l8, nl_l16, Znth; simpl; assumption.

Section Pref.
Variables (azp bzp am bm sh ozp omin omax : Z) (A B : list Z).
Let nlk (k i : Z) : Z := nlane azp bzp am bm sh ozp omin omax (Znth (k + i) A 0) (Znth (k + i) B 0).

Lemma nlk_i8 : -128 <= omin <= 127 -> -128 <= omax <= 127 -> forall k i, -128 <= nlk k i <= 127.
Proof. intros H1 H2 k i. unfold nlk. apply nlane_i8; assumption. Qed.

Lemma pref_list : forall k L M m,
  nl_pref azp bzp am bm sh ozp omin omax A B k L -> Zlength M = m ->
  (forall j, 0 <= j < m -> Znth j M 0 = nlk k j) ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + m) (L ++ M).
Proof. intros. eapply nl_pref_app; eauto. Qed.

Lemma pref_l1 : forall k L x0,
  nl_pref azp bzp am bm sh ozp omin omax A B k L -> x0 = nlk k 0 ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + 1) (L ++ nl_l1 x0).
Proof.
  intros k L x0 H E0. eapply pref_list; [exact H | reflexivity | ].
  intros j Hj. assert (j = 0) by lia. subst j. exact E0.
Qed.

Lemma pref_b2 : forall k L x0 x1,
  -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  nl_pref azp bzp am bm sh ozp omin omax A B k L -> x0 = nlk k 0 -> x1 = nlk k 1 ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + 2) (L ++ nl_b2 (nl_u16 x0 x1)).
Proof.
  intros k L x0 x1 H1 H2 H H0 H0'. 
  assert (R : forall x, x = x0 \/ x = x1 -> -128 <= x <= 127).
  { intros x Hx. destruct Hx as [E|E]; rewrite E; [rewrite H0 | rewrite H0']; apply nlk_i8; assumption. }
  rewrite (nl_b2_u16 x0 x1 R).
  eapply pref_list; [eassumption | reflexivity | ].
  intros j Hj. assert (j = 0 \/ j = 1) as Hc by lia. destruct Hc as [Hc|Hc]; subst j; finlane.
Qed.

Lemma pref_b4 : forall k L x0 x1 x2 x3,
  -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  nl_pref azp bzp am bm sh ozp omin omax A B k L ->
  x0 = nlk k 0 -> x1 = nlk k 1 -> x2 = nlk k 2 -> x3 = nlk k 3 ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + 4) (L ++ nl_b4 (nl_u32 x0 x1 x2 x3)).
Proof.
  intros k L x0 x1 x2 x3 H1 H2 H E0 E1 E2 E3.
  assert (R : forall x, x = x0 \/ x = x1 \/ x = x2 \/ x = x3 -> -128 <= x <= 127).
  { intros x Hx. destruct Hx as [E|[E|[E|E]]]; rewrite E; [rewrite E0 | rewrite E1 | rewrite E2 | rewrite E3]; apply nlk_i8; assumption. }
  rewrite (nl_b4_u32 x0 x1 x2 x3 R).
  eapply pref_list; [eassumption | reflexivity | ].
  intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as Hc by lia. destruct Hc as [Hc|[Hc|[Hc|Hc]]]; subst j; finlane.
Qed.

Lemma pref_l8 : forall k L x0 x1 x2 x3 x4 x5 x6 x7,
  nl_pref azp bzp am bm sh ozp omin omax A B k L ->
  x0 = nlk k 0 -> x1 = nlk k 1 -> x2 = nlk k 2 -> x3 = nlk k 3 -> x4 = nlk k 4 -> x5 = nlk k 5 -> x6 = nlk k 6 -> x7 = nlk k 7 ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + 8) (L ++ nl_l8 x0 x1 x2 x3 x4 x5 x6 x7).
Proof.
  intros k L x0 x1 x2 x3 x4 x5 x6 x7 H E0 E1 E2 E3 E4 E5 E6 E7.
  eapply pref_list; [eassumption | reflexivity | ].
  intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) as Hc by lia.
  destruct Hc as [Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|Hc]]]]]]]; subst j; finlane.
Qed.

Lemma pref_l16 : forall k L x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15,
  nl_pref azp bzp am bm sh ozp omin omax A B k L ->
  x0 = nlk k 0 -> x1 = nlk k 1 -> x2 = nlk k 2 -> x3 = nlk k 3 -> x4 = nlk k 4 -> x5 = nlk k 5 -> x6 = nlk k 6 -> x7 = nlk k 7 ->
  x8 = nlk k 8 -> x9 = nlk k 9 -> x10 = nlk k 10 -> x11 = nlk k 11 -> x12 = nlk k 12 -> x13 = nlk k 13 -> x14 = nlk k 14 -> x15 = nlk k 15 ->
  nl_pref azp bzp am bm sh ozp omin omax A B (k + 16) (L ++ nl_l16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15).
Proof.
  intros k L x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 H E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15.
  eapply pref_list; [eassumption | reflexivity | ].
  intros j Hj. assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15) as Hc by lia.
  destruct Hc as [Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|[Hc|Hc]]]]]]]]]]]]]]]; subst j; finlane.
Qed.
End Pref.
