Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From MpEqHvxs8 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import Mp.MpModel Mp.MpModel2.
Require Import Spec.Observation.
Local Open Scope sac.

From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpObs MpTac MpTac2 MpTac3 MpX86Ctx.
From Spec Require Import Observation.

Lemma proof_of_equivalent_return_wit_1_split_goal_1 : equivalent_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof. unfold equivalent_return_wit_1. right. intros; pre_process; entailer!; first [ match goal with Hc : mp_ctx ?T ?F ?O ?fb ?K ?io ?is ?st ?oi ?C ?P ?w |- _ => pose proof (ctx_facts T F fb K io is st oi C P O (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ Hc)) as (HP & HC & Ho & HO) end | match goal with Hc : mp_ctxu ?T ?F ?O ?fb ?K ?io ?is ?st ?oi ?C ?P ?w |- _ => pose proof (ctx_facts T F fb K io is st oi C P O (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hc))) as (HP & HC & Ho & HO) end ]; apply mp_runz_obs; lia.
Qed.

