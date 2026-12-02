Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From RmaxSpec Require Import RmaxSpec.
From RmaxRvv Require Import Lanes rmax_char_strategy_goal rmax_char_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From RmaxRvv256 Require Import shim_assert_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_assert : shim_assert_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_assert_return_wit_1 : qcp_assert_return_wit_1.
Proof. unfold qcp_assert_return_wit_1; intros; entailer!. Qed.
End Checked_shim_assert.
