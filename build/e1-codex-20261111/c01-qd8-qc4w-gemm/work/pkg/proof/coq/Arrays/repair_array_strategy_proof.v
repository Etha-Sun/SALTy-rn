From Coq Require Import ZArith List.
From SimpleC.SL Require Import SeparationLogic.
From Qd8ArrayMatch Require Import repair_array_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma repair_array_strategy1_correctness : repair_array_strategy1.
Proof.
 pre_process_default. subst.
 sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma repair_array_strategy2_correctness : repair_array_strategy2.
Proof. pre_process_default;subst;sep_apply (UCharArray.full_to_undef_full p n2 l);cancel. Qed.
Lemma repair_array_strategy3_correctness : repair_array_strategy3.
Proof. pre_process_default;subst;sep_apply (UShortArray.full_to_undef_full p n2 l);cancel. Qed.
Lemma repair_array_strategy4_correctness : repair_array_strategy4.
Proof. pre_process_default;subst;sep_apply (FloatArray.full_to_undef_full p n2 l);cancel. Qed.
Lemma repair_array_strategy5_correctness : repair_array_strategy5.
Proof. pre_process_default;replace (p+a*sizeof(FLOAT)+b*sizeof(FLOAT)) with (p+(a+b)*sizeof(FLOAT)) by ring;entailer!. Qed.
Lemma repair_array_strategy6_correctness : repair_array_strategy6.
Proof. pre_process_default;replace (p+a*sizeof(FLOAT)+b*sizeof(FLOAT)) with (p+(a+b)*sizeof(FLOAT)) by ring;entailer!. Qed.
Lemma repair_array_strategy7_correctness : repair_array_strategy7.
Proof. pre_process_default;replace (p+a*sizeof(FLOAT)+b*sizeof(FLOAT)) with (p+(a+b)*sizeof(FLOAT)) by ring;entailer!. Qed.
Lemma repair_array_strategy8_correctness : repair_array_strategy8.
Proof. pre_process_default;replace (p+a*sizeof(FLOAT)+b*sizeof(FLOAT)) with (p+(a+b)*sizeof(FLOAT)) by ring;entailer!. Qed.
Lemma repair_array_strategy9_correctness : repair_array_strategy9.
Proof. pre_process_default;subst;entailer!. Qed.
Lemma repair_array_strategy10_correctness : repair_array_strategy10.
Proof. pre_process_default;Intros_p H;subst;cancel. Qed.
Lemma repair_array_strategy11_correctness : repair_array_strategy11.
Proof. pre_process_default;Intros_p Haddr;Intros_p Hcount;subst;cancel. Qed.
Lemma repair_array_strategy12_correctness : repair_array_strategy12.
Proof. pre_process_default;unfold NeonLib.NeonLib.some_all;sep_apply(FloatArray.full_to_mixed_full p n l);cancel. Qed.
Lemma repair_array_strategy13_correctness : repair_array_strategy13.
Proof. pre_process_default;unfold NeonLib.NeonLib.some_all;sep_apply(FloatArray.mixed_full_to_full p n l);cancel. Qed.
Module Checked : repair_array_Strategy_Correct.
 Definition repair_array_strategy1_correctness := repair_array_strategy1_correctness.
 Definition repair_array_strategy2_correctness := repair_array_strategy2_correctness.
 Definition repair_array_strategy3_correctness := repair_array_strategy3_correctness.
 Definition repair_array_strategy4_correctness := repair_array_strategy4_correctness.
 Definition repair_array_strategy5_correctness := repair_array_strategy5_correctness.
 Definition repair_array_strategy6_correctness := repair_array_strategy6_correctness.
 Definition repair_array_strategy7_correctness := repair_array_strategy7_correctness.
 Definition repair_array_strategy8_correctness := repair_array_strategy8_correctness.
 Definition repair_array_strategy9_correctness := repair_array_strategy9_correctness.
 Definition repair_array_strategy10_correctness := repair_array_strategy10_correctness.
 Definition repair_array_strategy11_correctness := repair_array_strategy11_correctness.
 Definition repair_array_strategy12_correctness := repair_array_strategy12_correctness.
 Definition repair_array_strategy13_correctness := repair_array_strategy13_correctness.
End Checked.
Print Assumptions repair_array_strategy1_correctness.
Print Assumptions repair_array_strategy2_correctness.
Print Assumptions repair_array_strategy3_correctness.
Print Assumptions repair_array_strategy4_correctness.
Print Assumptions repair_array_strategy5_correctness.
Print Assumptions repair_array_strategy6_correctness.
Print Assumptions repair_array_strategy7_correctness.
Print Assumptions repair_array_strategy8_correctness.
Print Assumptions repair_array_strategy9_correctness.
Print Assumptions repair_array_strategy10_correctness.
Print Assumptions repair_array_strategy11_correctness.
Print Assumptions repair_array_strategy12_correctness.
Print Assumptions repair_array_strategy13_correctness.
