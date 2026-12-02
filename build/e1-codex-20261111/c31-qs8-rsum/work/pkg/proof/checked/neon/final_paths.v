From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From Qs8Rsum Require Import Model Math MemoryFacts NeonMath.
From RsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full n_vpadalq_s8 n_vpadalq_s16 n_vmulq_s8 n_vld1q_s8 n_vmovq_n_s32 n_vmovq_n_s16 n_vaddvq_s32 rs_wide rs_narrow rs_prefix.
Lemma proof_of_test_neon_safety_wit_53 : test_neon_safety_wit_53.
Proof.
 unfold test_neon_safety_wit_53; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A W_2 input_2 start batch_2 retval; intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r in *.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   assert(Eidx:input_2-input_pre=batch_pre-batch_2)by lia;rewrite Eidx.
   apply rs_tail_result with(start:=start);try assumption;try lia.
   rewrite Z.rem_mod_nonneg in PreH17 by lia;assumption.
 }
 rewrite E.
 pose proof(rs_prefix_bound L batch_pre ltac:(lia) ltac:(assumption)).
 unfold rs_c004 in *;entailer!;lia.
Qed.
Print Assumptions proof_of_test_neon_safety_wit_53.
Lemma proof_of_test_neon_safety_wit_54 : test_neon_safety_wit_54.
Proof.
 unfold test_neon_safety_wit_54; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A W_2 input_2 start batch_2 retval; intros.
 subst batch_2; rewrite Z.sub_0_r in *.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r in *.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   apply rs_no_tail_result with(start:=start);try assumption;lia.
 }
 rewrite E.
 pose proof(rs_prefix_bound L batch_pre ltac:(lia) ltac:(assumption)).
 unfold rs_c004 in *;entailer!;lia.
Qed.
Print Assumptions proof_of_test_neon_safety_wit_54.
Lemma proof_of_test_neon_return_wit_1 : test_neon_return_wit_1.
Proof.
 unfold test_neon_return_wit_1; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A W_2 input_2 start batch_2 retval; intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r in *.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   assert(Eidx:input_2-input_pre=batch_pre-batch_2)by lia;rewrite Eidx.
   apply rs_tail_result with(start:=start);try assumption;try lia.
   rewrite Z.rem_mod_nonneg in PreH17 by lia;assumption.
 }
 rewrite E.
 entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_1.
Lemma proof_of_test_neon_return_wit_2 : test_neon_return_wit_2.
Proof.
 unfold test_neon_return_wit_2; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch A W_2 input_2 start batch_2 retval; intros.
 subst batch_2; rewrite Z.sub_0_r in *.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r in *.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   apply rs_no_tail_result with(start:=start);try assumption;lia.
 }
 rewrite E.
 entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_2.
Lemma proof_of_test_neon_return_wit_3 : test_neon_return_wit_3.
Proof.
 unfold test_neon_return_wit_3; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch retval; intros.
 subst batch; rewrite Z.sub_0_r in *.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 repeat rewrite Z.quot_1_r in *.
 prop_apply(CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply(rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   apply rs_wide_result;try assumption;lia.
 }
 rewrite E.
 entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_3.
