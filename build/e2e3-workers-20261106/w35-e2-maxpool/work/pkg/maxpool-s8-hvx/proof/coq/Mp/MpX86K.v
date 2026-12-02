(* MpX86K: tactics of the x86 kernel VCs (the x86 units use the over-read slack w = 15 in mp_ctx). *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpTac MpTac2 MpTac3 MpX86 MpX86Ctx MpX86Tac MpX86Chunk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac kx_sub3 := try (repeat rewrite sub3).
Ltac kx_regok := try (repeat first [ apply reg_ok_min_epi8 | apply reg_ok_max_epi8 | apply reg_ok_min_epu8 | apply reg_ok_max_epu8 | apply reg_ok_loadu | apply reg_ok_set1 ]).
Ltac x86_ctx0 := first
  [ match goal with H : mp_ctx _ _ _ _ _ _ _ _ _ _ _ 15 |- _ => pose proof (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ H) as Hctx0 end
  | match goal with H : mp_ctxu _ _ _ _ _ _ _ _ _ _ _ 15 |- _ => pose proof (ctx_weak0 _ _ _ _ _ _ _ _ _ _ _ _ (proj1 H)) as Hctx0 end ].
Ltac kx_loop := repeat (first [ solve [ repeat split; lia ] | solve [ cancel ] ]).
Ltac kx_tac :=
  try (entailer!); kx_sub3; try (unfold UndefStructPred__m128i; csimpl); kx_sub3; try x86_sub; kx_regok; kx_loop;
  try (apply UCharArray.full_to_undef_full); try (apply CharArray.full_to_undef_full); try (apply UIntArray.full_to_undef_full).
