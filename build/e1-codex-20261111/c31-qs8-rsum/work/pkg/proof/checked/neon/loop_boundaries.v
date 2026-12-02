From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From Qs8Rsum Require Import Model Math MemoryFacts NeonMath.
From RsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full n_vpadalq_s8 n_vpadalq_s16 n_vmulq_s8 n_vld1q_s8 n_vmovq_n_s32 n_vmovq_n_s16 n_vaddvq_s32 rs_wide rs_narrow rs_prefix.
Lemma proof_of_test_neon_entail_wit_4 : test_neon_entail_wit_4.
Proof.
 unfold test_neon_entail_wit_4; left.
 intros params_pre output_pre input_pre batch_pre Init L W_2 input_2 batch_2 A W_3 input current_batch batch; intros.
 assert (E:current_batch=0) by lia; subst current_batch.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 Exists (n_vpadalq_s16 W_3 A).
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 entailer!.
 replace (batch_pre-(batch-2048)) with ((batch_pre-batch)+2048) by lia.
 apply rs_drain_wide; try assumption; lia.
Qed.
Lemma proof_of_test_neon_entail_wit_5 : test_neon_entail_wit_5.
Proof.
 unfold test_neon_entail_wit_5; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch; intros.
 Exists (n_vmovq_n_s16 0) W (batch_pre-batch).
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 entailer!.
 replace (batch_pre-(batch_pre-batch)-batch) with 0 by lia.
 apply rs_narrow_zero.
 all: replace (batch_pre-(batch_pre-batch)-batch) with 0 by lia; reflexivity.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_4.
Print Assumptions proof_of_test_neon_entail_wit_5.
