From Coq Require Import ZArith Lia.
From Qu8Rdsum Require Import ControlModel.
Local Open Scope Z_scope.

(* The integer expression in frozen A is evaluated before conversion to double.
   These facts do not provide a contract for floor or an FP conversion rule. *)
Lemma n_original_batch_count : forall rows,
 0 <= rows -> (rows+251)/252 = rd_ceil252 rows.
Proof.
 intros rows Hr.
 pose proof (Z.div_mod rows 252 ltac:(lia)) as E.
 pose proof (Z.mod_pos_bound rows 252 ltac:(lia)) as M.
 pose proof (Z.div_mod (rows+251) 252 ltac:(lia)) as E'.
 pose proof (Z.mod_pos_bound (rows+251) 252 ltac:(lia)) as M'.
 unfold rd_ceil252.
 destruct (Z.eqb_spec (rows mod 252) 0); lia.
Qed.

Lemma n_original_signed_counts : forall rows,
 1 <= rows <= 16777216 ->
 0 <= rows <= 2147483647 /\
 1 <= rd_ceil252 rows <= 66578 /\
 0 <= rows+251 <= 18446744073709551615.
Proof.
 intros rows Hr.
 pose proof (Z.div_mod (rows+251) 252 ltac:(lia)) as E.
 pose proof (Z.mod_pos_bound (rows+251) 252 ltac:(lia)) as M.
 rewrite <- n_original_batch_count by lia; lia.
Qed.

Lemma n_original_remaining_signed : forall rows r,
 0 <= r <= rows -> rows <= 16777216 ->
 0 <= Z.max 0 (r-252) <= 2147483647.
Proof.
 intros rows r Hr Hrows.
 destruct (Z_le_gt_dec r 252).
 - rewrite Z.max_l by lia; lia.
 - rewrite Z.max_r by lia; lia.
Qed.

Lemma n_current_batch_signed : forall r cb,
 0 < r <= 16777216 -> 0 < cb <= rd_min252 r ->
 -6 <= cb-7 <= 2147483647 /\ 0 <= rd_min252 r <= 252.
Proof.
 intros r cb Hr Hcb; unfold rd_min252 in *.
 pose proof (Z.le_min_l r 252); pose proof (Z.le_min_r r 252).
 pose proof (Z.min_glb r 252 0 ltac:(lia) ltac:(lia)); lia.
Qed.

Print Assumptions n_original_batch_count.
Print Assumptions n_original_signed_counts.
Print Assumptions n_original_remaining_signed.
Print Assumptions n_current_batch_signed.
