From NeonLib Require Import NeonLib.
From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_2 : test_neon_entail_wit_2.
Proof.
 unfold test_neon_entail_wit_2. left. intros.
 rewrite PreH3 in *.
 repeat rewrite Z.mul_1_r in *.
 subst input output.
 replace (0-PM) with (-PM) by lia.
 replace (0-NM) with (-NM) by lia.
 fold (qlr_neon_block (win_get (batch_pre-batch) 8 A) ZP PM NM OZ).
 rewrite neon_block_values.
 2: { rewrite window_length by lia. lia. }
 2: { apply byte_list_window. assumption. }
 2: { lia. }
 sep_apply (char_merge output_pre (batch_pre-batch) 8
  (qlr_values (batch_pre-batch) ZP PM NM OZ A)
  (qlr_values 8 ZP PM NM OZ (win_get (batch_pre-batch) 8 A))).
 - rewrite <- values_append by lia.
   entailer!.
   replace (batch_pre-(batch-8)) with (batch_pre-batch+8) by lia.
   apply derivable1_refl.
 - lia.
 - lia.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_2.
