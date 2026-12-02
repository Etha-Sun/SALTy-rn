From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import C005Bounds NeonOriginalCountFacts.
Local Open Scope Z_scope.
Lemma neon_r53_quotient : forall rows,
 0<=rows<=16777216 -> 0<=(rows+251) ÷ 252<=66578.
Proof.
 intros rows Hr;rewrite Z.quot_div_nonneg by lia.
 destruct (Z.eq_dec rows 0);[subst;cbn;lia|].
 pose proof(C005_batch_count rows ltac:(lia));lia.
Qed.
Lemma neon_r53_ceil : forall rows,
 0<=rows -> (rows+251) ÷ 252=e1_ceil252 rows.
Proof. intros;rewrite Z.quot_div_nonneg by lia;apply neon_original_batch_count;assumption. Qed.
Lemma neon_r53_signed_rows : forall rows,
 0<=rows<=16777216 -> signed_last_nbits rows 32=rows.
Proof.
 intros;apply signed_last_nbits_eq;[lia|change(-2147483648<=rows<2147483648);lia].
Qed.
Lemma neon_r53_signed_batches : forall rows,
 0<=rows<=16777216 ->
 signed_last_nbits ((rows+251) ÷ 252) 32=(rows+251) ÷ 252.
Proof.
 intros;pose proof(neon_r53_quotient rows H).
 apply signed_last_nbits_eq;[lia|change(-2147483648<=(rows+251) ÷ 252<2147483648);lia].
Qed.
Print Assumptions neon_r53_quotient.
Print Assumptions neon_r53_ceil.
Print Assumptions neon_r53_signed_rows.
Print Assumptions neon_r53_signed_batches.
