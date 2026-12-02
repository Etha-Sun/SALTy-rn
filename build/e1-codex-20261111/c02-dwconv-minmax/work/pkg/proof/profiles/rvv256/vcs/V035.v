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
From DwconvRvv256 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow.
Require Import DwconvRvv256.Registers.
Local Open Scope sac.

From Dwconv Require Import SourceWindowTactics SourceAddresses KernelTactics NeonKernelTactics NeonTailTactics KernelAddresses RvvStoreBridge RvvKernelTactics RvvFinishTactics RvvMemoryTactics.
Lemma proof_of_test_rvv_entail_wit_7 : test_rvv_entail_wit_7.
Proof. timeout 90 (unfold test_rvv_entail_wit_7; left;source_prepare;rvv_bounds W;Exists (dw_write_span ST_2 (dw_output_at D ow+4*(dw_channels D-c_rem)) (rv_vse_f32_list (vsl_app vf c_rem) (rb_loaded F P D (dw_channels D-c_rem) (vsl_app vf c_rem) ow (dw_get F &((params_pre) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (dw_get F &((params_pre) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) T0_2 T1_2 T2_2 T3_2 T4_2 T5_2 T6_2 T T_3 T_5 T_7 T_8))) T_6 T_4 T_2 T3_2 T2_2 T1_2 T0_2;rewrite ?dw_unsigned64;replace(dw_channels D*4)with(4*dw_channels D)in * by ring;rewrite (dw_output_chunk_next F P W D ow (dw_channels D-c_rem)) by (try assumption;lia);unfold dw_vload in *;rvv_weight_addresses D (dw_channels D-c_rem) (vsl_app vf c_rem);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;rvv_loop_pure F P W D|unfold rb_loaded,rb_vector,dw_vload;rvv_weight_addresses D (dw_channels D-c_rem) (vsl_app vf c_rem);replace((dw_channels D-c_rem)*4)with(4*(dw_channels D-c_rem))in * by ring;rvv_normal_frame]). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_7.
