From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibLengths NeonLibV16Facts.
Require Import NeonControlFacts NeonMemoryFacts NeonKernelFacts NeonGroupFacts NeonWindowFacts NeonOutputFacts NeonTailFacts NeonChainFacts NeonR53Facts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Ltac scalar_casts :=
 repeat match goal with
 | |- context[signed_last_nbits ?x 32] =>
   let E:=fresh "Cast" in
   assert(E:signed_last_nbits x 32=x)by
    (apply signed_last_nbits_eq;[lia|change(-2147483648<=x<2147483648);lia]);
   rewrite E in *;clear E
 | |- context[unsigned_last_nbits ?x 64] =>
   let E:=fresh "Cast" in
   assert(E:unsigned_last_nbits x 64=x)by
    (apply unsigned_last_nbits_eq;change(0<=x<18446744073709551616);lia);
   rewrite E in *;clear E
 end.
Lemma proof_of_test_neon_partial_solve_wit_220_pure : test_neon_partial_solve_wit_220_pure.
Proof. unfold test_neon_partial_solve_wit_220_pure;intros;pre_process;
try (pose proof(neon_r53_quotient rows_pre ltac:(lia))as Q53);
try (rewrite (neon_r53_signed_rows rows_pre ltac:(lia))in *);
try (rewrite (neon_r53_signed_batches rows_pre ltac:(lia))in *);
try (rewrite <- (neon_r53_ceil rows_pre ltac:(lia))in *);
try (pose proof(e1_min252_bounds r ltac:(lia))as Cap53);
scalar_casts;
entailer_with ltac:(scalar_casts;lia).
Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_220_pure.
