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
Lemma proof_of_xnn_reduce_min_u8_return_wit_1 : xnn_reduce_min_u8_return_wit_1.
Proof.
  unfold xnn_reduce_min_u8_return_wit_1. right. intros.
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH7 ltac:(rngs)) as (p20 & p21 & p22 & p23 & p24 & p25 & p26 & p27).
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH6 ltac:(rngs)) as (p30 & p31 & p32 & p33 & p34 & p35 & p36 & p37).
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH5 ltac:(rngs)) as (p40 & p41 & p42 & p43 & p44 & p45 & p46 & p47).
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH4 ltac:(rngs)) as (p50 & p51 & p52 & p53 & p54 & p55 & p56 & p57).
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH3 ltac:(rngs)) as (p60 & p61 & p62 & p63 & p64 & p65 & p66 & p67).
  destruct (lane_of_pack_u8 _ _ _ _ _ _ _ _ _ PreH2 ltac:(rngs)) as (p70 & p71 & p72 & p73 & p74 & p75 & p76 & p77).
  rewrite PreH1, p70, p60, p61, p50, p51, p52, p53, p40, p41, p42, p43, p44, p45, p46, p47,
    p20, p21, p22, p23, p24, p25, p26, p27, p30, p31, p32, p33, p34, p35, p36, p37.
  entailer!.
Qed.
