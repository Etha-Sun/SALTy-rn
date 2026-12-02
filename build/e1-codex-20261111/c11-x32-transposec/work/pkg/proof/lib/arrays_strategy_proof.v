From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From ArrayStrategies Require Import arrays_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma arrays_strategy1_correctness : arrays_strategy1.
Proof. pre_process_default. Intros_p Hpayload. subst. cancel. Qed.
Lemma arrays_strategy2_correctness : arrays_strategy2.
Proof. pre_process_default. subst. cancel. Qed.
Lemma arrays_strategy3_correctness : arrays_strategy3.
Proof. pre_process_default. subst. sep_apply UIntArray.full_to_undef_full. cancel. Qed.
Lemma arrays_strategy4_correctness : arrays_strategy4.
Proof. pre_process_default. Intros_p Hpayload. subst. cancel. Qed.

Module CheckedArrays : arrays_Strategy_Correct.
  Definition arrays_strategy1_correctness : arrays_strategy1 := arrays_strategy1_correctness.
  Definition arrays_strategy2_correctness : arrays_strategy2 := arrays_strategy2_correctness.
  Definition arrays_strategy3_correctness : arrays_strategy3 := arrays_strategy3_correctness.
  Definition arrays_strategy4_correctness : arrays_strategy4 := arrays_strategy4_correctness.
End CheckedArrays.

Print Assumptions arrays_strategy1_correctness.
Print Assumptions arrays_strategy2_correctness.
Print Assumptions arrays_strategy3_correctness.
Print Assumptions arrays_strategy4_correctness.
