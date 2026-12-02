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
Lemma proof_of_test_neon_entail_wit_10 : test_neon_entail_wit_10.
Proof. timeout 90 (unfold test_neon_entail_wit_10; right;source_prepare;assert(Hv:dw_valid F P W D)by assumption;pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 0 Hv ltac:(lia) ltac:(lia))as[Hp0 Hn0];pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 1 Hv ltac:(lia) ltac:(lia))as[Hp1 Hn1];pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 2 Hv ltac:(lia) ltac:(lia))as[Hp2 Hn2];rewrite Z.mul_0_r,Z.add_0_r in Hp0,Hn0;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;repeat split;assumption|entailer!]). Qed.
Print Assumptions proof_of_test_neon_entail_wit_10.
