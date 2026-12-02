From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From ArgmaxPool Require Import NeonPoolEnv.
From NeonV8 Require Import a_v8_strategy_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Lemma a_v8_strategy1_correctness : a_v8_strategy1.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst;try lia.
 entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy2_correctness : a_v8_strategy2.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst;try lia.
 entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy3_correctness : a_v8_strategy3.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst;try lia.
 entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy4_correctness : a_v8_strategy4.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst;try lia.
 entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy5_correctness : a_v8_strategy5.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst;try lia.
 sep_apply UIntArray.full_to_undef_full.
 entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy6_correctness : a_v8_strategy6.
Proof. pre_process_default. unfold a_v8_store.
 destruct(Z.eqb_spec done 0);subst.
 - entailer!.
 - sep_apply UIntArray.full_to_undef_full. entailer!.
Qed.
Lemma a_v8_strategy7_correctness : a_v8_strategy7.
Proof. pre_process_default. entailer!;try(subst;apply derivable1_refl). Qed.
Lemma a_v8_strategy8_correctness : a_v8_strategy8.
Proof. pre_process_default. entailer!;try(subst;apply derivable1_refl). Qed.
