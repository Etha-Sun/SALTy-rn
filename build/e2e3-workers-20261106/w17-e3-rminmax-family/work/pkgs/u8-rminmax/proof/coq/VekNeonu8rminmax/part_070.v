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
Lemma proof_of_xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_3 : xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_3.
Proof.
  unfold xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_3. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia.
  Exists (vgen (fun _ => Imax) 16) (vgen (fun _ => Imax) 16) (vgen (fun _ => Imin) 16) (vgen (fun _ => Imin) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - batch_pre) with 0 by lia.
  all: first [ (apply lane_init_off_min; lia) | (apply lane_init_off_max; lia) ].
Qed.
