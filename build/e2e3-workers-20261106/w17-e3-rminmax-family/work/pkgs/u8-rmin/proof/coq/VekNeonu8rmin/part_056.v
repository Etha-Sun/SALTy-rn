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
From VekNeonu8rmin Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

From VekNeonu8rmin Require Import kernel_pre.
Lemma proof_of_xnn_u8_rmin_ukernel__neon_u32_acc2_entail_wit_5 : xnn_u8_rmin_ukernel__neon_u32_acc2_entail_wit_5.
Proof.
  unfold xnn_u8_rmin_ukernel__neon_u32_acc2_entail_wit_5. right. intros.
  sbst. szn.
  Exists V1_2 (vgen (fun j => zmin (Znth j V0_2 0) (Znth j V1_2 0)) 16).
  entailer!.
  all: try fin1.
  apply lane_merge_min; assumption.
Qed.
