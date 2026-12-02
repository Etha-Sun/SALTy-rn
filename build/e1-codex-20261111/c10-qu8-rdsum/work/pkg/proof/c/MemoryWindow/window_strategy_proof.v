From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import SeparationLogic.
From Qu8Rdsum Require Import ArrayWindow.
From MemWindow Require Import window_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma window_strategy1_correctness : window_strategy1.
Proof.
 unfold window_strategy1;intros p n m0;Intros.
 sep_apply (rd_read_extract m0 p n ltac:(lia) ltac:(assumption)).
 entailer!.
 Intros_R. apply_sepcon_adjoint. Intros. subst. entailer!.
Qed.
Lemma window_strategy2_correctness : window_strategy2.
Proof.
 unfold window_strategy2;intros p n m0;Intros.
 sep_apply (rd_read_restore m0 p n ltac:(lia) ltac:(assumption)).
 entailer!.
 apply_sepcon_adjoint. entailer!.
Qed.
Print Assumptions window_strategy1_correctness.
Print Assumptions window_strategy2_correctness.
Lemma window_strategy3_correctness : window_strategy3.
Proof.
 pre_process_default. sep_apply UShortArray.full_to_undef_full. entailer!.
Qed.
Lemma window_strategy4_correctness : window_strategy4.
Proof.
 pre_process_default. sep_apply UIntArray.full_to_undef_full. entailer!.
Qed.
Lemma window_strategy5_correctness : window_strategy5.
Proof.
 pre_process_default. sep_apply UCharArray.full_to_undef_full. entailer!.
Qed.
Print Assumptions window_strategy3_correctness.
Print Assumptions window_strategy4_correctness.
Print Assumptions window_strategy5_correctness.
