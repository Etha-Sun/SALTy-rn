From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From c12_arrays Require Import c12_arrays_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma c12_arrays_strategy1_correctness : c12_arrays_strategy1.
Proof. pre_process_default. sep_apply UIntArray.full_to_undef_full. entailer!. Qed.
Lemma c12_arrays_strategy2_correctness : c12_arrays_strategy2.
Proof. pre_process_default. sep_apply UShortArray.full_to_undef_full. entailer!. Qed.
Lemma c12_arrays_strategy3_correctness : c12_arrays_strategy3.
Proof. pre_process_default. sep_apply UCharArray.full_to_undef_full. entailer!. Qed.
Lemma c12_arrays_strategy4_correctness : c12_arrays_strategy4.
Proof.
 pre_process_default.
 sep_apply_l_atomic (UShortArray.undef_full_split_to_undef_full p m n).
 - dump_pre_spatial. lia.
 - cbn [StoreUShortAsElement.sizeA]. rewrite sizeof_ushort.
   cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma c12_arrays_strategy5_correctness : c12_arrays_strategy5.
Proof. pre_process_default. Intros_p Hlist. subst l. subst n. rewrite UShortArray.full_empty. entailer!. Qed.
Lemma c12_arrays_strategy6_correctness : c12_arrays_strategy6.
Proof. pre_process_default. subst n. rewrite UShortArray.undef_full_empty. entailer!. Qed.
Lemma c12_arrays_strategy7_correctness : c12_arrays_strategy7.
Proof. pre_process_default. subst. cancel. Qed.
Print Assumptions c12_arrays_strategy1_correctness.
Print Assumptions c12_arrays_strategy2_correctness.
Print Assumptions c12_arrays_strategy3_correctness.
Print Assumptions c12_arrays_strategy4_correctness.
Print Assumptions c12_arrays_strategy5_correctness.
Print Assumptions c12_arrays_strategy6_correctness.
Print Assumptions c12_arrays_strategy7_correctness.
Lemma c12_arrays_strategy8_correctness : c12_arrays_strategy8.
Proof. pre_process_default. subst. cancel. Qed.
Print Assumptions c12_arrays_strategy8_correctness.
