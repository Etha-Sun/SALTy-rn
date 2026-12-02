Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From VekNeon Require Import neon_uchar_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedNeonUChar : neon_uchar_Strategy_Correct.

Lemma neon_uchar_strategy1_correctness : neon_uchar_strategy1.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    cancel (UCharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cancel.
Qed.

Lemma neon_uchar_strategy2_correctness : neon_uchar_strategy2.
Proof.
  pre_process_default.
  subst q j.
  replace (p + i * 1) with (p + i * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_seg p lo i hi (Znth (i - lo) l 0) l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

End CheckedNeonUChar.
