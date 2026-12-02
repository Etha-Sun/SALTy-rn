Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import neon_uchar_strategy_goal neon_uchar_strategy_proof.
From VekNeonu8rminmax Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

From VekNeonu8rminmax Require Import kernel_pre.
Lemma proof_of_xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_7 : xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_7.
Proof.
  unfold xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_7. left. intros.
  sbst. szn.
  prop_apply (UCharArray.full_Zlength input_pre batch_pre A). Intros_p HZ.
  pose proof (lane_tree_min Imin A (batch_pre - batch) V0_2 ltac:(assumption) ltac:(lia)) as HT.
  unfold tree16_min in HT.
  pose proof (lane_tree_max Imax A (batch_pre - batch) W0_2 ltac:(assumption) ltac:(lia)) as HT2.
  unfold tree16_max in HT2.
  pose proof (rmin_values_range_u8 Imin (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : u8_list A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR.
  pose proof (rmax_values_range_u8 Imax (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : u8_list A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR2.
  Exists W1_2 W0_2 V1_2 V0_2.
  entailer!.
  all: try fin1.
Qed.
