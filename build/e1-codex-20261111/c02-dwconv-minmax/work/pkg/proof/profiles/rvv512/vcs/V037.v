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
From DwconvRvv512 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow.
Require Import DwconvRvv512.Registers.
Local Open Scope sac.

From Dwconv Require Import SourceWindowTactics SourceAddresses KernelTactics NeonKernelTactics NeonTailTactics KernelAddresses RvvStoreBridge RvvKernelTactics RvvFinishTactics RvvMemoryTactics.
Lemma proof_of_test_rvv_entail_wit_8_2 : test_rvv_entail_wit_8_2.
Proof. timeout 90 (unfold test_rvv_entail_wit_8_2; right;source_prepare;Exists T_3 T_2 T T3_2 T2_2 T1_2 T0_2;unfold dw_vload in *;rewrite dw_B_inner_initial;entailer!). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_8_2.
