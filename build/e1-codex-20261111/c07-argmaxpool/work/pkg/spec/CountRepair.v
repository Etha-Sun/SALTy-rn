(* MSG-02j: unsigned counters. No INT_MAX or signed64 restriction. *)
From Coq Require Import ZArith List Lia.
From CountProof Require Import Model CountWitness.
Open Scope Z_scope.
Definition count_next9 (k : Z) : Z := if 9 <? k then k - 9 else 0.
Definition count_remaining (k : Z) : Z := k - 1.
Lemma next9_nonnegative : forall k, 0 <= count_next9 k.
Proof. intros k; unfold count_next9; destruct (9 <? k) eqn:H; [apply Z.ltb_lt in H|]; lia. Qed.
Lemma next9_unsigned_in_range : forall k,
  0 <= k <= 18446744073709551615 -> 0 <= count_next9 k <= 18446744073709551615.
Proof. intros k H; unfold count_next9; destruct (9 <? k) eqn:E; [apply Z.ltb_lt in E|]; lia. Qed.
Lemma next9_decreases : forall k, 0 < k -> count_next9 k < k.
Proof. intros k H; unfold count_next9; destruct (9 <? k) eqn:E; [apply Z.ltb_lt in E|]; lia. Qed.
Lemma next9_agrees_with_signed_continuation : forall k,
  0 < k -> (0 < k - 9 <-> 0 < count_next9 k).
Proof. intros k H; unfold count_next9; destruct (9 <? k) eqn:E;
       [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia. Qed.
Lemma next9_keeps_the_positive_remainder : forall k,
  9 < k -> count_next9 k = k - 9.
Proof. intros k H; unfold count_next9; assert (9 <? k = true) by (apply Z.ltb_lt; exact H); rewrite H0; reflexivity. Qed.
Lemma next9_stops_last_tile : forall k,
  0 < k <= 9 -> count_next9 k = 0.
Proof. intros k H; unfold count_next9; assert (9 <? k = false) by (apply Z.ltb_ge; lia); rewrite H0; reflexivity. Qed.
Lemma positive_pool_remaining_fits : forall k,
  1 <= k <= 18446744073709551615 -> 0 <= count_remaining k <= 18446744073709551615.
Proof. intros k H; unfold count_remaining; lia. Qed.
Lemma unroll_two_fits : forall k,
  2 < k <= 18446744073709551615 -> 1 <= k - 2 <= 18446744073709551615.
Proof. intros; lia. Qed.
(* Both loops execute exactly the same positive count states as their
   nonnegative mathematical descriptions; terminal negative k is unobserved. *)
Example large_unsigned_remaining : count_remaining pool_count = 2147483648.
Proof. reflexivity. Qed.
Definition fixed_b_large_model (prefix : list Z) : fp32 * Z :=
  if Z.ltb 0 (count_remaining pool_count) then late_scan prefix else (one, 0).
Theorem large_repaired_pair_model_agrees : forall prefix,
  late_scan prefix = fixed_b_large_model prefix.
Proof. intro prefix; reflexivity. Qed.
Theorem fixed_b_large_observation : forall prefix,
  observe (fixed_b_large_model prefix) = (1073741824, 2147483648).
Proof. intro prefix; change (observe (late_scan prefix) = (1073741824, 2147483648)); apply repaired_scan_observation. Qed.
Print Assumptions next9_nonnegative.
Print Assumptions next9_unsigned_in_range.
Print Assumptions next9_decreases.
Print Assumptions next9_agrees_with_signed_continuation.
Print Assumptions next9_keeps_the_positive_remainder.
Print Assumptions next9_stops_last_tile.
Print Assumptions positive_pool_remaining_fits.
Print Assumptions unroll_two_fits.
Print Assumptions large_unsigned_remaining.
Print Assumptions large_repaired_pair_model_agrees.
Print Assumptions fixed_b_large_observation.
