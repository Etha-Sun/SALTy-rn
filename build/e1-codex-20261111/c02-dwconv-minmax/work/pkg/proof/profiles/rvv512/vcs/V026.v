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
Lemma proof_of_test_rvv_entail_wit_5 : test_rvv_entail_wit_5.
Proof. timeout 90 (unfold test_rvv_entail_wit_5; right;source_prepare;Exists T6_2 T5_2 T4_2 T3_2 T2_2 T1_2 T0_2;rewrite ?dw_unsigned64 in *;rewrite dw_table_next by lia;rewrite dw_offset_next by lia;kernel_pointer_facts F P W D (ow+1);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|entailer!]). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_5.
