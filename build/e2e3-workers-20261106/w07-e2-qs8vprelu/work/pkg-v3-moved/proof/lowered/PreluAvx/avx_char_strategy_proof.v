Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From PreluAvx Require Import avx_char_strategy_goal.
Import Snaive_C_Rules64.
Require Import PreluSpec.AvxChar.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma avx_char_strategy4_correctness : avx_char_strategy4.
  pre_process_default.
Admitted.

Lemma avx_char_strategy6_correctness : avx_char_strategy6.
  pre_process_default.
Admitted.

Lemma avx_char_strategy7_correctness : avx_char_strategy7.
  pre_process_default.
Admitted.

Lemma avx_char_strategy14_correctness : avx_char_strategy14.
  pre_process_default.
Admitted.

Lemma avx_char_strategy18_correctness : avx_char_strategy18.
  pre_process_default.
Admitted.

Lemma avx_char_strategy13_correctness : avx_char_strategy13.
  pre_process_default.
Admitted.

Lemma avx_char_strategy15_correctness : avx_char_strategy15.
  pre_process_default.
Admitted.
