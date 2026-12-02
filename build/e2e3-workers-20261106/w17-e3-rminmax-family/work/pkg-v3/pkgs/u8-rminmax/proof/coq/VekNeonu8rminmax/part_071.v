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
Lemma proof_of_xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_4 : xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_4.
Proof.
  unfold xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_4. right. intros.
  sbst. szn.
  Exists (vgen (fun j => zmax (Znth j W1_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => zmax (Znth j W0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16)
         (vgen (fun j => zmin (Znth j V1_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => zmin (Znth j V0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - (batch - 32)) with ((batch_pre - batch) + 32) by lia.
  all: first [ (apply (lane_step_min 32 Imin A (batch_pre - batch) 0 V0_2); [lia|lia|lia|assumption])
             | (apply (lane_step_min 32 Imin A (batch_pre - batch) 16 V1_2); [lia|lia|lia|assumption])
             | (apply (lane_step_max 32 Imax A (batch_pre - batch) 0 W0_2); [lia|lia|lia|assumption])
             | (apply (lane_step_max 32 Imax A (batch_pre - batch) 16 W1_2); [lia|lia|lia|assumption]) ].
Qed.
