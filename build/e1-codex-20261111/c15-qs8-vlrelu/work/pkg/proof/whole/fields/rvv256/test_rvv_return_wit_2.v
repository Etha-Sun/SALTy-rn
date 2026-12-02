From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts RvvVector FastApply.
From QlrRvv256 Require Import unit_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Import ListNotations.
Opaque CharArray.full CharArray.undef_full UCharArray.full UCharArray.undef_full UShortArray.full UShortArray.undef_full.
Lemma proof_of_test_rvv_return_wit_2 : test_rvv_return_wit_2.
Proof.
 unfold test_rvv_return_wit_2. left. intros. char_width.
 assert(Hcap:retval=128)by lia. subst retval.
 assert(Hnil:T=[])by(apply list_len_zero;lia). subst T.
 repeat rewrite app_nil_r. repeat rewrite Z.sub_diag.
 rewrite (sublist_full (batch_pre+7) A) by assumption.
 fold(rv_fixed_block retval_2 128 A ZP PM NM OZ T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9).
 rewrite fixed_block_values by (try assumption;lia).
 rewrite bits_store by lia.
 assert(Hall:batch_pre=retval_2)by lia. subst batch_pre.
 repeat rewrite Z.sub_diag. repeat rewrite CharArray.undef_full_empty.
 direct_cancel2.
Qed.
Print Assumptions proof_of_test_rvv_return_wit_2.
