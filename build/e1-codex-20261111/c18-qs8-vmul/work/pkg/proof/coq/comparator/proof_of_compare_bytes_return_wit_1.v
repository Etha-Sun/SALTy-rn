From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Comparator Require Import flat_goal.
From Qs8Model Require Import ComparatorModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_compare_bytes_return_wit_1 : compare_bytes_return_wit_1.
Proof. unfold compare_bytes_return_wit_1. first [solve [right;intros;subst;rewrite ?sizeof_char in *;entailer!;try lia;try reflexivity;try(apply qs8_prefix_zero);try(exact(@qs8_prefix_step A B i ltac:(lia) ltac:(assumption) ltac:(assumption)));try(exact(@qs8_cmp_mismatch A B i ltac:(assumption)));try(unfold qs8_cmp_result;left;split;[reflexivity|eapply qs8_prefix_done;eauto;lia])] | solve [intros;subst;rewrite ?sizeof_char in *;entailer!;try lia;try reflexivity;try(apply qs8_prefix_zero);try(exact(@qs8_prefix_step A B i ltac:(lia) ltac:(assumption) ltac:(assumption)));try(exact(@qs8_cmp_mismatch A B i ltac:(assumption)));try(unfold qs8_cmp_result;left;split;[reflexivity|eapply qs8_prefix_done;eauto;lia])] | solve [left;intros;subst;rewrite ?sizeof_char in *;entailer!;try lia;try reflexivity;try(apply qs8_prefix_zero);try(exact(@qs8_prefix_step A B i ltac:(lia) ltac:(assumption) ltac:(assumption)));try(exact(@qs8_cmp_mismatch A B i ltac:(assumption)));try(unfold qs8_cmp_result;left;split;[reflexivity|eapply qs8_prefix_done;eauto;lia])]]. Qed.
Print Assumptions proof_of_compare_bytes_return_wit_1.
