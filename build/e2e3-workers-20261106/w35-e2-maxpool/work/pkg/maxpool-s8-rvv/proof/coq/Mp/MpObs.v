(* MpObs: the observation relation of the maxpool packages (the bytes of the output rectangle) and the fact that the model output does not depend on
   the initial contents of the output array outside that rectangle. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2 MpLemmas.
From Spec Require Import Observation.
Import ListNotations.
Local Open Scope Z_scope.

Lemma mp_run_obs : forall sg T F fb K ioff istride step oinc lo hi C Out1 Out2 n,
  Zlength Out1 = Zlength Out2 -> 0 <= oinc -> 0 < C -> (Z.of_nat n - 1) * oinc + C <= Zlength Out1 ->
  Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out1 n) = Zlength Out1 /\
  Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out2 n) = Zlength Out2 /\
  forall i, (exists p c, 0 <= p < Z.of_nat n /\ 0 <= c < C /\ i = p * oinc + c) ->
    Znth i (mp_run sg T F fb K ioff istride step oinc lo hi C Out1 n) 0 = Znth i (mp_run sg T F fb K ioff istride step oinc lo hi C Out2 n) 0.
Proof.
  intros sg T F fb K ioff istride step oinc lo hi C Out1 Out2 n HL Ho HC.
  induction n as [|m IH]; intros Hn.
  - simpl. split; [reflexivity | split; [lia | ]].
    intros i (p & c & Hp & _). lia.
  - assert (Hm : (Z.of_nat m - 1) * oinc + C <= Zlength Out1).
    { rewrite Nat2Z.inj_succ in Hn. nia. }
    destruct (IH Hm) as (L1 & L2 & Hagree).
    simpl.
    set (R := mp_row sg T F fb K ioff istride step lo hi C (Z.of_nat m)).
    assert (HR : Zlength R = C) by (unfold R, mp_row; apply mp_gen_length; lia).
    assert (Hoff0 : 0 <= Z.of_nat m * oinc) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Hoff : Z.of_nat m * oinc + Zlength R <= Zlength Out1).
    { rewrite HR. rewrite Nat2Z.inj_succ in Hn. nia. }
    split; [|split].
    + rewrite mp_write_length; [exact L1 | exact Hoff0 | rewrite L1; exact Hoff].
    + rewrite mp_write_length; [exact L2 | exact Hoff0 | rewrite L2; rewrite <- HL; exact Hoff].
    + intros i (p & c & Hp & Hc & Hi).
      try rewrite Nat2Z.inj_succ in Hp.
      assert (Hi1 : 0 <= i < Zlength Out1) by nia.
      assert (S2a : Z.of_nat m * oinc + Zlength R <= Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out1 m)) by (rewrite L1; exact Hoff).
      assert (S3a : 0 <= i < Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out1 m)) by (rewrite L1; exact Hi1).
      assert (S2b : Z.of_nat m * oinc + Zlength R <= Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out2 m)) by (rewrite L2; lia).
      assert (S3b : 0 <= i < Zlength (mp_run sg T F fb K ioff istride step oinc lo hi C Out2 m)) by (rewrite L2; lia).
      rewrite (mp_write_nth _ _ _ _ Hoff0 S2a S3a).
      rewrite (mp_write_nth _ _ _ _ Hoff0 S2b S3b).
      destruct (Z.ltb_spec i (Z.of_nat m * oinc)) as [H1|H1].
      * apply Hagree. exists p, c. split; [|split; [exact Hc|exact Hi]].
        destruct (Z.eq_dec p (Z.of_nat m)) as [E|E].
        -- subst p. exfalso. nia.
        -- lia.
      * destruct (Z.ltb_spec i (Z.of_nat m * oinc + Zlength R)) as [H2|H2].
        -- reflexivity.
        -- apply Hagree. exists p, c. split; [|split; [exact Hc|exact Hi]].
           destruct (Z.eq_dec p (Z.of_nat m)) as [E|E].
           ++ subst p. rewrite HR in H2. nia.
           ++ lia.
Qed.

Lemma mp_runz_obs : forall sg T F fb K ioff istride step oinc lo hi C P Out1 Out2,
  Zlength Out1 = Zlength Out2 -> 0 <= oinc -> 0 < C -> 0 < P -> (P - 1) * oinc + C <= Zlength Out1 ->
  outputs_related P C oinc (mp_runz sg T F fb K ioff istride step oinc lo hi C Out1 P) (mp_runz sg T F fb K ioff istride step oinc lo hi C Out2 P).
Proof.
  intros sg T F fb K ioff istride step oinc lo hi C P Out1 Out2 HL Ho HC HP Hf.
  unfold mp_runz, outputs_related.
  assert (HPn : Z.of_nat (Z.to_nat P) = P) by (apply Z2Nat.id; lia).
  destruct (mp_run_obs sg T F fb K ioff istride step oinc lo hi C Out1 Out2 (Z.to_nat P) HL Ho HC ltac:(rewrite HPn; exact Hf)) as (L1 & L2 & Hag).
  split; [rewrite L1, L2; exact HL|].
  intros i (p & c & Hp & Hc & Hi).
  apply Hag. exists p, c. rewrite HPn. auto.
Qed.
