From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelFacts KernelMemoryFacts NeonKernelFacts NeonControlFacts NeonR53Facts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem rd_read rd_rest e1_v16 e1_v32 e1_prefix n_vdupq_n_s32 n_vmovq_n_s16 n_vld1_s8 n_vaddw_s8 n_vget_low_s16 n_vget_high_s16 n_vaddw_s16 n_vld1q_s32 n_vaddq_s32 n_vst1q_s32 n_vld1_s32 n_vadd_s32 n_vget_low_s32 n_vst1_s32 n_vextq_s32 n_vgetq_lane_s32 UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_partial_solve_wit_197_pure : test_neon_partial_solve_wit_197_pure.
Proof. unfold test_neon_partial_solve_wit_197_pure;left;intros.
assert(B4:b4=1)by lia;assert(B2:b2=1)by lia;assert(B1:b1=0)by lia.
rewrite B4,B2,B1 in *.
assert(C:channels=6)by lia;rewrite C in *.
repeat match goal with |-context[Z.land ?a ?b]=>let v:=eval vm_compute in(Z.land a b)in let E:=fresh in assert(E:Z.land a b=v)by reflexivity;rewrite E end;repeat rewrite Zsublist_Zsublist by lia.
entailer_with ltac:(first[reflexivity|lia|solve[f_equal;lia]]).
Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_197_pure.
