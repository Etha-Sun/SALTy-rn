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
Lemma proof_of_test_neon_entail_wit_2_6 : test_neon_entail_wit_2_6.
Proof. timeout 90 (unfold test_neon_entail_wit_2_6; right;source_prepare;rewrite ?dw_unsigned64 in *;rewrite dw_table_next by lia;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;repeat first[assumption|split|reflexivity];rewrite ?Z.mul_0_r,?Z.add_0_r;first[solve[lia]|solve[apply dw_input_row_offset0;try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[apply(dw_input_row_offset P D (dw_width D-output_width) 1);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[apply(dw_input_row_offset P D (dw_width D-output_width) 2);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;pose proof(dw_input_row_zero P D (dw_width D-output_width) 0) as Hz;rewrite Z.mul_0_r,Z.add_0_r in Hz;apply Hz;try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;apply(dw_input_row_zero P D (dw_width D-output_width) 1);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;apply(dw_input_row_zero P D (dw_width D-output_width) 2);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]]|entailer!]). Qed.
Print Assumptions proof_of_test_neon_entail_wit_2_6.
