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
Lemma proof_of_test_rvv_entail_wit_3_4 : test_rvv_entail_wit_3_4.
Proof. timeout 90 (unfold test_rvv_entail_wit_3_4; left;source_prepare;pose proof(dw_padding_bounds(dw_channels D));try source_return;rvv_bounds W;Exists ST_2 T_4 T_3 T_2 T;change(dw_input D)with(dw_table D 0)in *;change(dw_offset D)with(dw_offset_at D 0)in *;change(dw_out D)with(dw_output_at D 0)in *;rvv_rewrite_rows P D 0;rewrite ?dw_word64_add_l,?dw_word64_add_r;replace((dw_channels D-c_rem)*4)with(4*(dw_channels D-c_rem))in * by ring;rewrite (dw_output_chunk_address F P W D 0 (dw_channels D-c_rem)) by (try assumption;lia);kernel_weights D (dw_channels D-c_rem) (vsl_app vf c_rem);unfold dw_vload in *;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|try source_return;rvv_normal_frame]). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_3_4.
