From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts RvvVector FastApply.
From QlrRvv512 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import ListNotations.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_rvv_entail_wit_1 : test_rvv_entail_wit_1.
Proof.
 unfold test_rvv_entail_wit_1. left. intros. char_width.
 assert(Hcap:retval=256)by lia. subst retval.
 assert(Hnil:T=[])by(apply list_len_zero;lia). subst T.
 repeat rewrite app_nil_r. repeat rewrite Z.sub_diag.
 rewrite (sublist_full (batch_pre+7) A) by assumption.
 fold(rv_fixed_block retval_2 256 A ZP PM NM OZ T_2 T_4 T_5 T_6 T_7 T_8 T_9 T_10).
 rewrite fixed_block_values by (try assumption;lia).
 rexists T_3. rexists T_11.
 replace (batch_pre-(batch_pre-retval_2-retval_3)-retval_2-retval_3) with 0 by lia.
 repeat rewrite Z.add_0_l. repeat rewrite Z.sub_0_r.
 replace (input_pre+retval_2-input_pre) with retval_2 by lia.
 rewrite (sublist_full (batch_pre+7) A) by assumption.
 replace (0-PM) with (-PM) by lia. replace (0-NM) with (-NM) by lia.
 repeat rewrite qlr_values_zero. repeat rewrite CharArray.full_empty.
 asrt_simpl_pure.
 forget_rhs. direct_cancel2.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_1.
