Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VekLib Require Import Vspec NeonModel NeonLanes.
From VekNeon Require Import neon_char_strategy_goal neon_char_strategy_proof.
From VekNeons8rminmax Require Import kernel_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

From VekNeons8rminmax Require Import kernel_pre.
Lemma proof_of_xnn_s8_rminmax_ukernel__neon_u32_acc2_entail_wit_10_1 : xnn_s8_rminmax_ukernel__neon_u32_acc2_entail_wit_10_1.
Proof.
  unfold xnn_s8_rminmax_ukernel__neon_u32_acc2_entail_wit_10_1. right. intros.
  sbst. szn.
  Exists W1_2 W0_2 V1_2 V0_2.
  prop_apply (CharArray.missing_i_Zlength input_pre (batch_pre - batch) 0 batch_pre A); Intros_p HZ.
  sep_apply (merge_cell_s8 input_pre (batch_pre - batch) batch_pre (Znth (batch_pre - batch) A 0) A); [|lia].
  rewrite replace_Znth_Znth.
  assert (HR : (-128) <= Znth (batch_pre - batch) A 0 <= 127) by (match goal with H : s8_list A batch_pre |- _ => apply H; lia end).
  try rewrite (s8_id _ HR) in *.
  replace (batch_pre - (batch - 1)) with ((batch_pre - batch) + 1) by lia.
  try rewrite rmin_values_step in * by lia.
  try rewrite rmax_values_step in * by lia.
  try unfold zmin in *. try unfold zmax in *.
  entailer!.
  all: try fin1.
Qed.
