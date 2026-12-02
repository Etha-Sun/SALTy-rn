(* Generic list vocabulary shared by the NEON and AVX lane libraries of the qs8-f32-vcvt package:
   agen/Znth facts and the "output prefix" predicate used by the loop invariants. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From VcvtLanes Require Import LaneBase.
Import ListNotations.
Local Open Scope Z_scope.

Definition agen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).

Lemma Zlength_agen : forall {A : Type} n (g : Z -> A), 0 <= n -> Zlength (agen n g) = n.
Proof.
  intros A n g H. unfold agen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_agen : forall {A : Type} n (g : Z -> A) j d, 0 <= j < n -> Znth j (agen n g) d = g j.
Proof.
  intros A n g j d H. unfold agen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

(* L is the first k lanes of an element-wise output of the input X: lane j is related to input j by Rl *)
Definition cvt_pref (Rl : Z -> fp32 -> Prop) (X : list Z) (k : Z) (L : list fp32) : Prop :=
  Zlength L = k /\ forall j, 0 <= j < k -> Rl (Znth j X 0) (Znth j L (of32 0)).

Definition cvt_rel (Rl : Z -> fp32 -> Prop) (X : list Z) (L : list fp32) : Prop :=
  Zlength L = Zlength X /\ forall j, 0 <= j < Zlength X -> Rl (Znth j X 0) (Znth j L (of32 0)).

Lemma cvt_pref_nil : forall Rl X, cvt_pref Rl X 0 nil.
Proof. intros. split; [reflexivity | intros; lia]. Qed.

Lemma cvt_pref_app : forall Rl X k L l n,
  cvt_pref Rl X k L -> 0 <= n -> Zlength l = n ->
  (forall j, 0 <= j < n -> Rl (Znth (k + j) X 0) (Znth j l (of32 0))) ->
  cvt_pref Rl X (k + n) (L ++ l).
Proof.
  intros Rl X k L l n [HL HP] Hn Hl Hj. split.
  - rewrite Zlength_app. lia.
  - intros j Hjj.
    destruct (Z_lt_ge_dec j k) as [Hlt | Hge].
    + rewrite app_Znth1 by lia. apply HP. lia.
    + rewrite app_Znth2 by lia. rewrite HL.
      replace j with (k + (j - k)) at 1 by lia. apply Hj. lia.
Qed.

Lemma cvt_pref_rel : forall Rl X k L, cvt_pref Rl X k L -> 0 <= k -> k <= Zlength X ->
  cvt_rel Rl (sublist 0 k X) L.
Proof.
  intros Rl X k L [HL HP] Hk HX.
  assert (Hs : Zlength (sublist 0 k X) = k) by (apply Zlength_sublist0; lia).
  split.
  - rewrite Hs. exact HL.
  - intros i Hi. rewrite Hs in Hi. rewrite Znth_sublist0 by lia. apply HP. lia.
Qed.
