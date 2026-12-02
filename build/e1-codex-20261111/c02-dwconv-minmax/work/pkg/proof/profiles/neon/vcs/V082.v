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
Lemma proof_of_test_neon_entail_wit_5 : test_neon_entail_wit_5.
Proof. timeout 90 (unfold test_neon_entail_wit_5; source_prepare;assert(Hmod:(dw_channels D-c) mod 4=0)by(apply dw_rem4_to_mod;assumption);assert(Hpad:dw_padding(dw_channels D)=dw_channels D-c+4)by(apply dw_padding_tail;[lia|assumption]);assert(Hcases:c=1 \/ c=2 \/ c=3)by lia;destruct Hcases as[Hcase|[Hcase|Hcase]];subst c;[Left;Left;Exists ST_2|Left;Right;Exists ST_2|Right;Exists ST_2];kernel_frame F P W D). Qed.
Print Assumptions proof_of_test_neon_entail_wit_5.
