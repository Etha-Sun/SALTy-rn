(* Helpers of the differential-test checks (the generated DiffData_*.v / DiffCheck_*.v import this).
   Every check is a closed boolean computation proved by vm_compute; a datum is (inputs, observed hardware outputs). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint leqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && leqb a' b'
  | _, _ => false
  end.
Lemma leqb_true : forall a b, leqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; simpl in H; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. subst. f_equal. auto.
Qed.

Lemma In_Zseq_range : forall n j, 0 <= j < n -> In j (Zseq 0 (Z.to_nat n)).
Proof.
  intros n j H.
  pose proof (nth_In (Zseq 0 (Z.to_nat n)) 0%Z (n := Z.to_nat j) ltac:(rewrite Zseq_length; lia)) as HI.
  rewrite Zseq_nth in HI by (try rewrite Zseq_length; lia).
  replace (0 + Z.of_nat (Z.to_nat j)) with j in HI by lia. exact HI.
Qed.

(* lane-wise relation checks, lists of n lanes *)
Definition relb2 (okb : Z -> Z -> Z -> bool) (n : Z) (X Y R : list Z) : bool :=
  (Zlength R =? n) && forallb (fun j => okb (Znth j X 0) (Znth j Y 0) (Znth j R 0)) (Zseq 0 (Z.to_nat n)).
Definition relb3 (okb : Z -> Z -> Z -> Z -> bool) (n : Z) (X Y W R : list Z) : bool :=
  (Zlength R =? n) && forallb (fun j => okb (Znth j X 0) (Znth j Y 0) (Znth j W 0) (Znth j R 0)) (Zseq 0 (Z.to_nat n)).

Lemma relb2_sound : forall okb n X Y R, relb2 okb n X Y R = true ->
  Zlength R = n /\ forall j, 0 <= j < n -> okb (Znth j X 0) (Znth j Y 0) (Znth j R 0) = true.
Proof.
  intros okb n X Y R H. unfold relb2 in H. apply andb_true_iff in H as [H1 H2].
  split; [apply Z.eqb_eq; exact H1|].
  intros j Hj. rewrite forallb_forall in H2. apply H2. apply In_Zseq_range; exact Hj.
Qed.
Lemma relb3_sound : forall okb n X Y W R, relb3 okb n X Y W R = true ->
  Zlength R = n /\ forall j, 0 <= j < n -> okb (Znth j X 0) (Znth j Y 0) (Znth j W 0) (Znth j R 0) = true.
Proof.
  intros okb n X Y W R H. unfold relb3 in H. apply andb_true_iff in H as [H1 H2].
  split; [apply Z.eqb_eq; exact H1|].
  intros j Hj. rewrite forallb_forall in H2. apply H2. apply In_Zseq_range; exact Hj.
Qed.

(* the relations of the library are implied by the boolean checks *)
Lemma R_add_of_relb : forall n X Y R, relb2 okb_add_ps n X Y R = true ->
  Zlength R = n /\ forall j, 0 <= j < n -> ok_add_ps (Znth j X 0) (Znth j Y 0) (Znth j R 0).
Proof.
  intros n X Y R H. destruct (relb2_sound _ _ _ _ _ H) as [H1 H2]. split; [exact H1|].
  intros j Hj. apply okb_add_ps_iff. apply H2; exact Hj.
Qed.
Lemma R_mul_of_relb : forall n X Y R, relb2 okb_mul_ps n X Y R = true ->
  Zlength R = n /\ forall j, 0 <= j < n -> ok_mul_ps (Znth j X 0) (Znth j Y 0) (Znth j R 0).
Proof.
  intros n X Y R H. destruct (relb2_sound _ _ _ _ _ H) as [H1 H2]. split; [exact H1|].
  intros j Hj. apply okb_mul_ps_iff. apply H2; exact Hj.
Qed.
