Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From RmaxNeon Require Import byte_arrays_strategy_goal.
Import Snaive_C_Rules64.
Require Import RmaxSpec.RmaxSpec.
Require Import RmaxNeon.Model.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedByteArrays : byte_arrays_Strategy_Correct.

Lemma byte_arrays_strategy1_correctness : byte_arrays_strategy1.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (CHAR))
      by (rewrite sizeof_char; lia).
    cancel (CharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cancel.
Qed.

Lemma byte_arrays_strategy2_correctness : byte_arrays_strategy2.
Proof.
  pre_process_default.
  subst q j.
  replace (p + i * 1) with (p + i * sizeof (CHAR))
    by (rewrite sizeof_char; lia).
  sep_apply_l_atomic (CharArray.missing_i_merge_to_seg p lo i hi (Znth (i - lo) l 0) l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

End CheckedByteArrays.
