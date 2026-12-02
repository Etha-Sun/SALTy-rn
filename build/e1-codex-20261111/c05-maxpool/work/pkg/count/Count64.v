(* Count-only evidence for MSG-02g: no kernel VC or ISA refinement claim. *)
From Coq Require Import ZArith Lia List.
From compcert.lib Require Import Integers.
Import ListNotations.
Local Open Scope Z_scope.

Definition original_init (k : Z) : Z := Int.signed (Int.repr k) - 9.
Definition fixed_init (k : Z) : Z := Int64.signed (Int64.repr k) - 9.
Definition large_k : Z := 2147549184.

Theorem large_geometry :
  large_k = 65536 * 32769 /\
  2147483647 < large_k < 4294967296 /\
  8 * large_k = 17180393472 /\
  8 * large_k < 18446744073709551616.
Proof. unfold large_k; lia. Qed.

Theorem original_large_skips :
  Int.signed (Int.repr large_k) = -2147418112 /\
  original_init large_k = -2147418121 /\
  Int.min_signed <= original_init large_k <= Int.max_signed /\
  ~ 0 < original_init large_k.
Proof. vm_compute; intuition congruence. Qed.

Theorem fixed_large_starts :
  Int64.signed (Int64.repr large_k) = large_k /\
  fixed_init large_k = 2147549175 /\
  0 < fixed_init large_k.
Proof. vm_compute; intuition congruence. Qed.

Theorem large_fixed_pass_schedule :
  fixed_init large_k = 9 * 238616575 /\
  (forall j : Z, 0 <= j < 238616575 ->
    0 < fixed_init large_k - 9 * j <= Int64.max_signed) /\
  fixed_init large_k - 9 * 238616575 = 0 /\
  9 + 9 * 238616575 = large_k.
Proof.
  assert (H : fixed_init large_k = 2147549175) by (vm_compute; reflexivity).
  assert (Hm : Int64.max_signed = 9223372036854775807) by (vm_compute; reflexivity).
  rewrite H, Hm; unfold large_k; repeat split; intros; lia.
Qed.

(* This is derived from the byte extent of a valid LP64 pointer table,
   rather than adding an input K<=INT_MAX restriction to the kernel spec. *)
Theorem pointer_table_extent_implies_ptrdiff_cast : forall k : Z,
  0 <= k -> 8 * k <= 18446744073709551615 ->
  Int64.signed (Int64.repr k) = k /\
  Int64.min_signed <= fixed_init k <= Int64.max_signed.
Proof.
  intros k Hk Hbytes.
  assert (Hcast : Int64.signed (Int64.repr k) = k).
  { apply Int64.signed_repr.
    change (-9223372036854775808 <= k <= 9223372036854775807); lia. }
  split; [exact Hcast|].
  unfold fixed_init; rewrite Hcast.
  change (-9223372036854775808 <= k - 9 <= 9223372036854775807); lia.
Qed.

Theorem positive_step_safe : forall r : Z,
  0 < r <= Int64.max_signed ->
  Int64.min_signed <= r - 9 <= Int64.max_signed /\
  0 <= Z.max 0 (r - 9) < r.
Proof.
  intros r H.
  change (0 < r <= 9223372036854775807) in H.
  change (-9223372036854775808 <= r - 9 <= 9223372036854775807 /\
          0 <= Z.max 0 (r - 9) < r).
  destruct (Z_le_gt_dec 0 (r - 9)).
  - rewrite Z.max_r by lia; lia.
  - rewrite Z.max_l by lia; lia.
Qed.

Theorem small_count_unchanged : forall k : Z,
  0 <= k <= Int.max_signed -> original_init k = fixed_init k.
Proof.
  intros k H; unfold original_init, fixed_init.
  rewrite Int.signed_repr, Int64.signed_repr; try reflexivity.
  - change (0 <= k <= 2147483647) in H.
    change (-9223372036854775808 <= k <= 9223372036854775807); lia.
  - change (0 <= k <= 2147483647) in H.
    change (-2147483648 <= k <= 2147483647); lia.
Qed.

(* Separate UB witness: the chosen large_k witness above does NOT overflow. *)
Theorem int_min_subtraction_undefined_witness :
  Int.signed (Int.repr 2147483648) = Int.min_signed /\
  Int.signed (Int.repr 2147483648) - 9 < Int.min_signed.
Proof. vm_compute; intuition congruence. Qed.

(* Numeric illustration on exact finite values, deliberately independent of
   float contracts and C memory. The connection to the actual C traversal is
   a source-analysis obligation, not asserted by these list lemmas. *)
Fixpoint max_fold (xs : list Z) (acc : Z) : Z :=
  match xs with [] => acc | x :: rest => max_fold rest (Z.max acc x) end.

Lemma max_fold_app : forall xs ys a,
  max_fold (xs ++ ys) a = max_fold ys (max_fold xs a).
Proof. induction xs; intros; simpl; auto. Qed.

Lemma max_fold_ones : forall n : nat, max_fold (repeat 1 n) 1 = 1.
Proof. induction n; simpl; auto. Qed.

(* Do not expand a two-billion-element unary nat during rewrite matching.
   This changes proof reduction only, not the theorem or any assumption. *)
Local Opaque Z.to_nat.
Theorem finite_window_counterexample_model :
  max_fold (repeat 1 9) 1 = 1 /\
  max_fold (repeat 1 (Z.to_nat (large_k - 1)) ++ [100]) 1 = 100.
Proof.
  split; [apply max_fold_ones|].
  rewrite max_fold_app, max_fold_ones; reflexivity.
Qed.

Print Assumptions large_geometry.
Print Assumptions original_large_skips.
Print Assumptions fixed_large_starts.
Print Assumptions large_fixed_pass_schedule.
Print Assumptions pointer_table_extent_implies_ptrdiff_cast.
Print Assumptions positive_step_safe.
Print Assumptions small_count_unchanged.
Print Assumptions int_min_subtraction_undefined_witness.
Print Assumptions finite_window_counterexample_model.
