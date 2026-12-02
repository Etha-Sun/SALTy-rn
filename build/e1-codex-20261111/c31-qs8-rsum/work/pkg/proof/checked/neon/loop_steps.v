From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From Qs8Rsum Require Import Model Math MemoryFacts NeonMath.
From RsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full n_vpadalq_s8 n_vpadalq_s16 n_vmulq_s8 n_vld1q_s8 n_vmovq_n_s32 n_vmovq_n_s16 n_vaddvq_s32 rs_wide rs_narrow rs_prefix.
Lemma proof_of_test_neon_entail_wit_3 : test_neon_entail_wit_3.
Proof.
 unfold test_neon_entail_wit_3; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A_2 W_3 input_2 current_batch batch_2; intros.
 rewrite Z.rem_mod_nonneg in PreH13 by lia.
 assert (HC:16<=current_batch) by (apply rs_multiple16_positive; lia).
 assert (U:unsigned_last_nbits(current_batch-16)64=current_batch-16).
 { apply unsigned_last_nbits_eq. change(0<=current_batch-16<18446744073709551616);lia. }
 rewrite U.
 repeat rewrite Z.rem_mod_nonneg by lia.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r.
 repeat rewrite Z.rem_mod_nonneg in * by lia.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(Hraw:Forall(fun a=>0<=a<65536)A_2) by (eapply rs_narrow_unsigned; eassumption).
 assert(Eidx:input_2-input_pre=(batch_pre-batch_2)+(2048-current_batch)) by lia.
 rewrite Eidx.
 assert(Hnew:rs_narrow L (batch_pre-batch_2) ((2048-current_batch)+16)
 (n_vpadalq_s8 A_2(n_vld1q_s8(win_get((batch_pre-batch_2)+(2048-current_batch))16 L)))).
 { apply rs_narrow_step_general; try assumption; try lia.
   apply rs_multiple16_complement; assumption. }
 Exists (n_vpadalq_s8 A_2(n_vld1q_s8(win_get((batch_pre-batch_2)+(2048-current_batch))16 L))) W_3.
 entailer!; try lia.
 replace (2048-(current_batch-16)) with ((2048-current_batch)+16) by lia; exact Hnew.
 all: apply rs_multiple16_sub16; assumption.
Qed.
Lemma proof_of_test_neon_entail_wit_6 : test_neon_entail_wit_6.
Proof.
 unfold test_neon_entail_wit_6; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A_2 W_3 input_2 start_2 batch_2; intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r.
 repeat rewrite Z.rem_mod_nonneg in * by lia.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(Hraw:Forall(fun a=>0<=a<65536)A_2) by (eapply rs_narrow_unsigned; eassumption).
 assert(Eidx:input_2-input_pre=start_2+(batch_pre-start_2-batch_2)) by lia.
 rewrite Eidx.
 assert(Hnew:rs_narrow L start_2 ((batch_pre-start_2-batch_2)+16)
 (n_vpadalq_s8 A_2(n_vld1q_s8(win_get(start_2+(batch_pre-start_2-batch_2))16 L)))).
 { apply rs_narrow_step_general; try assumption; lia. }
 Exists (n_vpadalq_s8 A_2(n_vld1q_s8(win_get(start_2+(batch_pre-start_2-batch_2))16 L))) W_3 start_2.
 entailer!; try lia.
 - replace (batch_pre-start_2-(batch_2-16)) with ((batch_pre-start_2-batch_2)+16) by lia; exact Hnew.
 - replace (batch_pre-start_2-(batch_2-16)) with ((batch_pre-start_2-batch_2)+16) by lia.
   replace (batch_pre-start_2-batch_2+16) with ((batch_pre-start_2-batch_2)+1*16) by ring.
   rewrite Z.rem_mod_nonneg by lia.
   rewrite Z.mod_add by lia; assumption.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_3.
Print Assumptions proof_of_test_neon_entail_wit_6.
