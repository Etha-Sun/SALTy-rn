Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From SimpleC.SL Require Import Mem.
From C30Strategies Require Import c30_compare_array_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module CheckedComparatorStrategies : c30_compare_array_Strategy_Correct.
Lemma c30_compare_array_strategy1_correctness : c30_compare_array_strategy1.
Proof.
  pre_process_default; subst q.
  prop_apply (UCharArray.full_Zlength p n l).
  Intros_p Hlen.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial. lia.
  - unfold StoreUCharAsElement.storeA.
    cancel (UCharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]; cancel.
Qed.
Lemma c30_compare_array_strategy2_correctness : c30_compare_array_strategy2.
Proof.
  pre_process_default; subst q j.
  unfold StoreUCharAsElement.storeA.
  pose proof (UCharArray.missing_i_merge_to_seg p lo i hi
       (Znth (i-lo) l 0) l ltac:(lia)) as HH.
  cbn [StoreUCharAsElement.storeA sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in HH.
  sep_apply HH. rewrite replace_Znth_Znth. cancel.
Qed.
Lemma c30_compare_array_strategy3_correctness : c30_compare_array_strategy3.
Proof. pre_process_default; unfold UCharArray.full; entailer!. Qed.
Lemma c30_compare_array_strategy4_correctness : c30_compare_array_strategy4.
Proof. pre_process_default; Intros; subst; entailer!. Qed.

Lemma c30_compare_array_strategy5_correctness : c30_compare_array_strategy5.
Proof. pre_process_default. subst. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite Z.add_0_r. cancel. Qed.

Lemma c30_compare_array_strategy6_correctness : c30_compare_array_strategy6.
Proof. pre_process_default. subst. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size]. rewrite Z.add_0_r. apply UCharArray.full_to_undef_full. Qed.
End CheckedComparatorStrategies.
Include CheckedComparatorStrategies.
