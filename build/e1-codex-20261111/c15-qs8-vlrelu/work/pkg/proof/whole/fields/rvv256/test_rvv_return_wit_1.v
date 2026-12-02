From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts RvvVector FastApply.
From QlrRvv256 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import ListNotations.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_rvv_return_wit_1 : test_rvv_return_wit_1.
Proof.
 unfold test_rvv_return_wit_1. left. intros. char_width.
 replace positive_multiplier with (-PM) in * by lia.
 replace (0-NM) with (-NM) by lia.
 fold(rv_fixed_block vl_n 128 (sublist(batch_pre-batch-vl_c-vl_n+vl_c)(batch_pre+7) A)
  ZP PM NM OZ TN T_12 T_13 T_14 T_15 T_16 T_17 T_18).
 rewrite fixed_block_values.
 2:lia.
 2:rewrite Zlength_sublist_Z by lia;lia.
 2:apply byte_list_sublist;assumption.
 2:lia.
 2:lia.
 repeat rewrite bits_store by (rewrite Zlength_sublist_Z by lia;lia).
 rewrite(values_suffix (batch_pre-batch-vl_c-vl_n+vl_c)(batch_pre+7)vl_n ZP PM NM OZ A)by lia.
 rewrite(values_suffix (batch_pre-batch-vl_c-vl_n)(batch_pre+7)vl_c ZP PM NM OZ A)by lia.
 assert(Hb:batch=0)by lia. subst batch.
 repeat rewrite Z.sub_0_r. subst output. repeat rewrite Z.sub_0_r.
 replace ((batch_pre-(batch_pre-vl_c-vl_n)-vl_c)-vl_n) with 0 by lia.
 repeat rewrite CharArray.undef_full_empty.
 fsep_apply(char_extend_values output_pre (batch_pre-vl_c-vl_n) vl_c ZP PM NM OZ A ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (output_pre+(batch_pre-vl_c-vl_n)+vl_c) with (output_pre+(batch_pre-vl_c-vl_n+vl_c)) by lia.
 fsep_apply(char_extend_values output_pre (batch_pre-vl_c-vl_n+vl_c) vl_n ZP PM NM OZ A ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (batch_pre-vl_c-vl_n+vl_c+vl_n) with batch_pre by lia.
 asrt_simpl_pure. direct_cancel2.
Qed.
Print Assumptions proof_of_test_rvv_return_wit_1.
