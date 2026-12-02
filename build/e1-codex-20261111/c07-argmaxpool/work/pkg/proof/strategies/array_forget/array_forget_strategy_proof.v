From Coq Require Import ZArith List.
From SimpleC.SL Require Import SeparationLogic.
From ArrayForget Require Import array_forget_strategy_goal.
Import Snaive_C_Rules64. Local Open Scope sac.
Lemma array_forget_strategy1_correctness : array_forget_strategy1.
Proof. pre_process_default. sep_apply UIntArray.full_to_undef_full. entailer!. Qed.
Lemma array_forget_strategy2_correctness : array_forget_strategy2.
Proof. pre_process_default. sep_apply UCharArray.full_to_undef_full. entailer!. Qed.
Lemma array_forget_strategy3_correctness : array_forget_strategy3.
Proof. pre_process_default. sep_apply FloatArray.full_to_undef_full. entailer!. Qed.
