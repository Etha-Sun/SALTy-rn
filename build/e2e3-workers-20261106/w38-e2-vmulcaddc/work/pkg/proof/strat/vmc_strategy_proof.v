Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From VmcStrat Require Import vmc_strategy_goal.
Import Snaive_C_Rules64.
Require Import Vmc.VmcSpec.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

(* an overwrite may forget an initialised temporary vector *)
Lemma vmc_strategy1_correctness : vmc_strategy1.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n l). cancel.
Qed.

(* a zero-length undefined array is empty *)
Lemma vmc_strategy2_correctness : vmc_strategy2.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
