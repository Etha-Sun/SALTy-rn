From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From QlrStrat Require Import qlr_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma qlr_strategy1_correctness : qlr_strategy1.
Proof. pre_process_default. subst. simpl. rewrite Z.add_0_r. entailer!. Qed.
Lemma qlr_strategy2_correctness : qlr_strategy2.
Proof. pre_process_default. subst. sep_apply CharArray.full_to_undef_full. entailer!. Qed.
Lemma qlr_strategy3_correctness : qlr_strategy3.
Proof. pre_process_default. subst. simpl. rewrite Z.add_0_r. entailer!. Qed.
Lemma qlr_strategy4_correctness : qlr_strategy4.
Proof. pre_process_default. subst. sep_apply UCharArray.full_to_undef_full. entailer!. Qed.
Lemma qlr_strategy5_correctness : qlr_strategy5.
Proof. pre_process_default. subst. simpl. rewrite Z.add_0_r. entailer!. Qed.
Lemma qlr_strategy6_correctness : qlr_strategy6.
Proof. pre_process_default. subst. sep_apply UShortArray.full_to_undef_full. entailer!. Qed.
Lemma qlr_strategy7_correctness : qlr_strategy7.
Proof. pre_process_default. subst. simpl. rewrite Z.add_0_r. entailer!. Qed.
Lemma qlr_strategy8_correctness : qlr_strategy8.
Proof. pre_process_default. subst. sep_apply UIntArray.full_to_undef_full. entailer!. Qed.
Lemma qlr_strategy9_correctness : qlr_strategy9.
Proof. pre_process_default. subst. entailer!. Qed.
Lemma qlr_strategy10_correctness : qlr_strategy10.
Proof. pre_process_default. subst. entailer!. Qed.
Lemma qlr_strategy11_correctness : qlr_strategy11.
Proof. pre_process_default. Qed.
Lemma qlr_strategy12_correctness : qlr_strategy12.
Proof. pre_process_default. subst q. sep_apply (CharArray.undef_full_split_to_undef_full p m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy13_correctness : qlr_strategy13.
Proof. pre_process_default. Qed.
Lemma qlr_strategy14_correctness : qlr_strategy14.
Proof. pre_process_default. subst q. sep_apply (UCharArray.undef_full_split_to_undef_full p m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy15_correctness : qlr_strategy15.
Proof. pre_process_default. subst q j. sep_apply (CharArray.undef_full_split_to_undef_full (p+i*sizeof(CHAR)) m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy16_correctness : qlr_strategy16.
Proof. pre_process_default. subst q j. sep_apply (UCharArray.undef_full_split_to_undef_full (p+i*sizeof(CHAR)) m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy17_correctness : qlr_strategy17.
Proof. pre_process_default. subst q j. sep_apply (CharArray.undef_full_split_to_undef_full (p+i*sizeof(CHAR)) m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy18_correctness : qlr_strategy18.
Proof. pre_process_default. subst q j. sep_apply (UCharArray.undef_full_split_to_undef_full (p+i*sizeof(CHAR)) m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy19_correctness : qlr_strategy19.
Proof. pre_process_default. subst q. sep_apply (CharArray.undef_full_split_to_undef_full p m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy20_correctness : qlr_strategy20.
Proof. pre_process_default. subst q. sep_apply (UCharArray.undef_full_split_to_undef_full p m n); [cbn [sizeof_front_end_type]; repeat rewrite Z.mul_1_r; entailer!; apply_sepcon_adjoint; entailer!|lia]. Qed.
Lemma qlr_strategy21_correctness : qlr_strategy21.
Proof. pre_process_default. subst. entailer!. Qed.
Lemma qlr_strategy22_correctness : qlr_strategy22.
Proof. pre_process_default. subst. entailer!. Qed.
Print Assumptions qlr_strategy1_correctness.
Print Assumptions qlr_strategy2_correctness.
Print Assumptions qlr_strategy3_correctness.
Print Assumptions qlr_strategy4_correctness.
Print Assumptions qlr_strategy5_correctness.
Print Assumptions qlr_strategy6_correctness.
Print Assumptions qlr_strategy7_correctness.
Print Assumptions qlr_strategy8_correctness.
Print Assumptions qlr_strategy9_correctness.
Print Assumptions qlr_strategy10_correctness.
Print Assumptions qlr_strategy11_correctness.
Print Assumptions qlr_strategy12_correctness.
Print Assumptions qlr_strategy13_correctness.
Print Assumptions qlr_strategy14_correctness.
Print Assumptions qlr_strategy15_correctness.
Print Assumptions qlr_strategy16_correctness.
Print Assumptions qlr_strategy17_correctness.
Print Assumptions qlr_strategy18_correctness.
Print Assumptions qlr_strategy19_correctness.
Print Assumptions qlr_strategy20_correctness.
Print Assumptions qlr_strategy21_correctness.
Print Assumptions qlr_strategy22_correctness.
