Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From XtP Require Import xt_x86_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

(* a fully initialised array of ints can be forgotten into an uninitialised one (re-assignment of a register variable) *)
Lemma xt_x86_strategy1_correctness : xt_x86_strategy1.
Proof.
  pre_process_default.
  sep_apply (UIntArray.full_to_undef_full p n l).
  cancel.
Qed.
