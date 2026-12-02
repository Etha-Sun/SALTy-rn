From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import C005Bounds.
From FloorCount Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma count_quotient_bound : forall rows,
 0 < rows <= 16777216 -> 1 <= (rows+251) ÷ 252 <= 66578.
Proof.
 intros rows Hr;rewrite Z.quot_div_nonneg by lia.
 pose proof (C005_batch_count rows ltac:(lia));lia.
Qed.

Module Checked <: flat_goal.VC_Correct.
Lemma proof_of_batch_count_safety_wit_1 : batch_count_safety_wit_1.
Proof. unfold batch_count_safety_wit_1;intros;entailer!. Qed.
Lemma proof_of_batch_count_safety_wit_2 : batch_count_safety_wit_2.
Proof. unfold batch_count_safety_wit_2;intros;entailer!. Qed.
Lemma proof_of_batch_count_safety_wit_3 : batch_count_safety_wit_3.
Proof. unfold batch_count_safety_wit_3;intros;entailer!. Qed.
Lemma proof_of_batch_count_return_wit_1 : batch_count_return_wit_1.
Proof.
 unfold batch_count_return_wit_1;left;intros;subst retval.
 pose proof (count_quotient_bound rows_pre ltac:(lia)).
 assert(E:signed_last_nbits ((rows_pre+251) ÷ 252) 32=(rows_pre+251) ÷ 252).
 { apply signed_last_nbits_eq;[lia|change(-2147483648<=(rows_pre+251) ÷ 252<2147483648);lia]. }
 rewrite E;entailer!.
Qed.
Lemma proof_of_batch_count_partial_solve_wit_1_pure : batch_count_partial_solve_wit_1_pure.
Proof.
 unfold batch_count_partial_solve_wit_1_pure;left;intros.
 pose proof(count_quotient_bound rows_pre ltac:(lia));entailer!.
Qed.
Lemma proof_of_batch_count_partial_solve_wit_1 : batch_count_partial_solve_wit_1.
Proof.
 unfold batch_count_partial_solve_wit_1;intros _;unfold batch_count_partial_solve_wit_1_aux;intros.
 pose proof(count_quotient_bound rows_pre ltac:(lia));entailer!.
Qed.
End Checked.
Print Assumptions Checked.proof_of_batch_count_safety_wit_1.
Print Assumptions Checked.proof_of_batch_count_safety_wit_2.
Print Assumptions Checked.proof_of_batch_count_safety_wit_3.
Print Assumptions Checked.proof_of_batch_count_return_wit_1.
Print Assumptions Checked.proof_of_batch_count_partial_solve_wit_1_pure.
Print Assumptions Checked.proof_of_batch_count_partial_solve_wit_1.
