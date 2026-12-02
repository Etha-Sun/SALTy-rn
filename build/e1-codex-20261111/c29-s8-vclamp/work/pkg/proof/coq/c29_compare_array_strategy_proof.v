Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From SimpleC.SL Require Import Mem.
From C29Strategies Require Import c29_compare_array_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module CheckedComparatorStrategies : c29_compare_array_Strategy_Correct.
Lemma c29_compare_array_strategy1_correctness : c29_compare_array_strategy1.
Proof.
  pre_process_default; subst q.
  prop_apply (CharArray.full_Zlength p n l).
  Intros_p Hlen.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial. lia.
  - unfold StoreCharAsElement.storeA.
    cancel (CharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]; cancel.
Qed.
Lemma c29_compare_array_strategy2_correctness : c29_compare_array_strategy2.
Proof.
  pre_process_default; subst q j.
  unfold StoreCharAsElement.storeA.
  pose proof (CharArray.missing_i_merge_to_seg p lo i hi
       (Znth (i-lo) l 0) l ltac:(lia)) as HH.
  cbn [StoreCharAsElement.storeA sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in HH.
  sep_apply HH. rewrite replace_Znth_Znth. cancel.
Qed.
Lemma c29_compare_array_strategy3_correctness : c29_compare_array_strategy3.
Proof. pre_process_default; unfold CharArray.full; entailer!. Qed.
Lemma c29_compare_array_strategy4_correctness : c29_compare_array_strategy4.
Proof. pre_process_default; Intros; subst; entailer!. Qed.

Lemma c29_compare_array_strategy5_correctness : c29_compare_array_strategy5.
Proof. pre_process_default. subst. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite Z.add_0_r. cancel. Qed.

Lemma c29_compare_array_strategy6_correctness : c29_compare_array_strategy6.
Proof. pre_process_default. subst. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite Z.add_0_r. apply CharArray.full_to_undef_full. Qed.
End CheckedComparatorStrategies.
Include CheckedComparatorStrategies.
