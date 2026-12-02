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
Lemma proof_of_xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_2 : xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_2.
Proof.
  unfold xnn_u8_rminmax_ukernel__neon_u32_acc2_entail_wit_2. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia. try replace (output_pre + 1) with (output_pre + 1) by lia. entailer!.
Qed.
