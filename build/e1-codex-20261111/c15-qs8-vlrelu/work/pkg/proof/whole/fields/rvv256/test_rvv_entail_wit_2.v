From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts RvvVector FastApply.
From QlrRvv256 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import ListNotations.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_rvv_entail_wit_2 : test_rvv_entail_wit_2.
Proof.
 unfold test_rvv_entail_wit_2. left. intros. char_width.
 replace positive_multiplier with (-PM) in * by lia.
 replace (0-NM) with (-NM) by lia.
 fold(rv_fixed_block vl_n 128 (sublist(batch_pre-batch-vl_c-vl_n+vl_c)(batch_pre+7) A)
  ZP PM NM OZ TN_2 T_12 T_13 T_15 T_16 T_17 T_18 T_19).
 rewrite fixed_block_values.
 2:lia.
 2:rewrite Zlength_sublist_Z by lia;lia.
 2:apply byte_list_sublist;assumption.
 2:lia.
 2:lia.
 rewrite bits_store by (rewrite Zlength_sublist_Z by lia;lia).
 rewrite(values_suffix (batch_pre-batch-vl_c-vl_n)(batch_pre+7)vl_c ZP PM NM OZ A)by lia.
 rexists T_14. rexists T_20.
 replace (batch_pre-(batch-retval_4)-vl_n-retval_4) with (batch_pre-batch-vl_c-vl_n+vl_c) by lia.
 replace (batch_pre-batch-vl_c-vl_n+vl_c+vl_n) with (batch_pre-batch) by lia.
 replace (input-input_pre) with (batch_pre-batch) by lia.
 subst output.
 fsep_apply(char_extend_values output_pre (batch_pre-batch-vl_c-vl_n) vl_c ZP PM NM OZ A ltac:(lia) ltac:(lia) ltac:(lia)).
 replace (output_pre+(batch_pre-batch-vl_c-vl_n)+vl_c) with (output_pre+(batch_pre-batch-vl_c-vl_n+vl_c)) by lia.
 replace (0-PM) with (-PM) by lia.
 forget_rhs. direct_cancel2;try undef_address_refl.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_2.
