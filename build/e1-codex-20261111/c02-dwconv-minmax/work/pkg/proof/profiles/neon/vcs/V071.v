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
From DwconvNeon Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow.
Require Import DwconvNeon.Registers.
Local Open Scope sac.

From Dwconv Require Import SourceWindowTactics SourceAddresses KernelTactics NeonKernelTactics NeonTailTactics KernelAddresses RvvStoreBridge RvvKernelTactics RvvFinishTactics RvvMemoryTactics.
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof. timeout 90 (unfold test_neon_entail_wit_1; left; source_prepare; Exists O; rewrite dw_table_zero,dw_offset_zero,dw_output_zero,dw_A_progress_initial; pose proof (dw_valid_first_pointer F P W D 0 PreH16 ltac:(lia)) as H0; pose proof (dw_valid_first_pointer F P W D 1 PreH16 ltac:(lia)) as H1; pose proof (dw_valid_first_pointer F P W D 2 PreH16 ltac:(lia)) as H2; cbn in H0,H1,H2; rewrite ?Z.add_0_r in H0; pose proof (dw_result_related_refl W D O); source_frame). Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
