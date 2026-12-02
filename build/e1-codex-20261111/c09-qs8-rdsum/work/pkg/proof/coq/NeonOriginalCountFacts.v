From Coq Require Import ZArith Lia.
Require Import C005Bounds NeonControlFacts.
Local Open Scope Z_scope.

(* Integer part of the frozen A expression, before conversion to double.
   These lemmas make no claim about floor or floating-point conversions. *)
Lemma neon_original_batch_count : forall rows,
 0 <= rows -> (rows+251)/252 = e1_ceil252 rows.
Proof.
 intros rows Hr.
 pose proof (Z.div_mod rows 252 ltac:(lia)) as E.
 pose proof (Z.mod_pos_bound rows 252 ltac:(lia)) as M.
 pose proof (Z.div_mod (rows+251) 252 ltac:(lia)) as E'.
 pose proof (Z.mod_pos_bound (rows+251) 252 ltac:(lia)) as M'.
 unfold e1_ceil252.
 destruct (Z.eqb_spec (rows mod 252) 0); lia.
Qed.

Lemma neon_original_signed_counts : forall rows,
 1 <= rows <= 16777216 ->
 0 <= rows <= 2147483647 /\
 1 <= e1_ceil252 rows <= 66578 /\
 0 <= rows+251 <= 18446744073709551615.
Proof.
 intros rows Hr; pose proof (C005_batch_count rows Hr).
 rewrite neon_original_batch_count in H by lia; lia.
Qed.

Lemma neon_original_remaining_signed : forall rows r,
 0 <= r <= rows -> rows <= 16777216 ->
 0 <= Z.max 0 (r-252) <= 2147483647.
Proof.
 intros rows r Hr Hrows.
 destruct (Z_le_gt_dec r 252).
 - rewrite Z.max_l by lia; lia.
 - rewrite Z.max_r by lia; lia.
Qed.

Print Assumptions neon_original_batch_count.
Print Assumptions neon_original_signed_counts.
Print Assumptions neon_original_remaining_signed.
