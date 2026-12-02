Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From VcvtCmp Require Import cmp_strategy_goal.
Require Import VektoSpec.Observation.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module CheckedCmpStrategies : cmp_Strategy_Correct.
Lemma cmp_strategy1_correctness : cmp_strategy1.
Proof.
  pre_process_default; subst q.
  prop_apply (FloatArray.full_Zlength p n l).
  Intros_p Hlen.
  sep_apply_l_atomic (FloatArray.full_split_to_missing_i p i n l fp32_zero).
  - dump_pre_spatial. lia.
  - unfold StoreFloatAsElement.storeA.
    cancel (FloatArray.missing_i p i 0 n l).
    Intros_r v __default_fp32.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    assert (Hi : 0 <= i < Zlength l) by (rewrite Hlen; lia).
    rewrite (Znth_indep l i fp32_zero __default_fp32 Hi).
    cancel.
Qed.
Lemma cmp_strategy2_correctness : cmp_strategy2.
Proof.
  pre_process_default; subst q j.
  unfold StoreFloatAsElement.storeA.
  sep_apply_l_atomic
    (FloatArray.missing_i_merge_to_seg p lo i hi
       (Znth (i-lo) l __default_fp32) l).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth. cancel.
Qed.
Lemma cmp_strategy3_correctness : cmp_strategy3.
Proof. pre_process_default; unfold FloatArray.full; entailer!. Qed.
Lemma cmp_strategy4_correctness : cmp_strategy4.
Proof. pre_process_default; Intros; subst; entailer!. Qed.
End CheckedCmpStrategies.
Include CheckedCmpStrategies.
Print Assumptions CheckedCmpStrategies.cmp_strategy1_correctness.
Print Assumptions CheckedCmpStrategies.cmp_strategy2_correctness.
