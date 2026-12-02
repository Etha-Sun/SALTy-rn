From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Ltac choose_tail b1 b2 b4 :=
 first[solve[Exists b1 b2 b4;entailer_with ltac:(intuition lia)] |
 eapply derivable1_trans;[|apply derivable1_orp_intros1];choose_tail b1 b2 b4 |
 eapply derivable1_trans;[|apply derivable1_orp_intros2];choose_tail b1 b2 b4].
Lemma proof_of_test_neon_entail_wit_25 : test_neon_entail_wit_25.
Proof. unfold test_neon_entail_wit_25;intros.
pose proof(e1_ceil252_bounds r ltac:(lia))as CB.
assert(Rzero:r=0)by(apply(proj1(e1_ceil252_zero_iff r ltac:(lia)));lia).
assert(Nzero:num_batches=0)by lia.
rewrite Rzero,Nzero in *;repeat rewrite Z.sub_0_r.
assert(Cases:channels=1 \/ channels=2 \/ channels=3 \/ channels=4 \/ channels=5 \/ channels=6 \/ channels=7 \/ channels=8 \/ channels=9 \/ channels=10 \/ channels=11 \/ channels=12 \/ channels=13 \/ channels=14 \/ channels=15)by lia.
destruct Cases as[C1|[C2|[C3|[C4|[C5|[C6|[C7|[C8|[C9|[C10|[C11|[C12|[C13|[C14|C15]]]]]]]]]]]]]].
- rewrite C1 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 0 0. entailer_with ltac:(intuition lia).
- rewrite C2 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 1 0. entailer_with ltac:(intuition lia).
- rewrite C3 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 1 0. entailer_with ltac:(intuition lia).
- rewrite C4 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 0 1. entailer_with ltac:(intuition lia).
- rewrite C5 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 0 1. entailer_with ltac:(intuition lia).
- rewrite C6 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 1 1. entailer_with ltac:(intuition lia).
- rewrite C7 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 1 1. entailer_with ltac:(intuition lia).
- rewrite C8 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 0 0. entailer_with ltac:(intuition lia).
- rewrite C9 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 0 0. entailer_with ltac:(intuition lia).
- rewrite C10 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 1 0. entailer_with ltac:(intuition lia).
- rewrite C11 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 1 0. entailer_with ltac:(intuition lia).
- rewrite C12 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 0 1. entailer_with ltac:(intuition lia).
- rewrite C13 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  Exists 1 0 1. entailer_with ltac:(intuition lia).
- rewrite C14 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 0 1 1. entailer_with ltac:(intuition lia).
- rewrite C15 in *;cbn [Z.land].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros1].
  eapply derivable1_trans;[|apply derivable1_orp_intros2].
  Exists 1 1 1. entailer_with ltac:(intuition lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_25.
