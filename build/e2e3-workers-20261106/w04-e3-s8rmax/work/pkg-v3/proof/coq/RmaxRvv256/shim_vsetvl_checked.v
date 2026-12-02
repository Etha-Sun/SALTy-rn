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
From RmaxRvv256 Require Import shim_vsetvl_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vsetvl : shim_vsetvl_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of___riscv_vsetvl_e8m8_safety_wit_1 : __riscv_vsetvl_e8m8_safety_wit_1.
Proof. unfold __riscv_vsetvl_e8m8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of___riscv_vsetvl_e8m8_safety_wit_2 : __riscv_vsetvl_e8m8_safety_wit_2.
Proof. unfold __riscv_vsetvl_e8m8_safety_wit_2; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of___riscv_vsetvl_e8m8_return_wit_1 : __riscv_vsetvl_e8m8_return_wit_1.
Proof.
  unfold __riscv_vsetvl_e8m8_return_wit_1; left; intros; entailer!.
  - unfold vsetvl_rel; lia.
Qed.
Lemma proof_of___riscv_vsetvl_e8m8_return_wit_2 : __riscv_vsetvl_e8m8_return_wit_2.
Proof.
  unfold __riscv_vsetvl_e8m8_return_wit_2; left; intros; entailer!.
  - unfold vsetvl_rel; lia.
Qed.
End Checked_shim_vsetvl.
