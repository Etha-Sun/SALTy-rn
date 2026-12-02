From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From Qs8Rsum Require Import Model Math MemoryFacts NeonMath.
From RsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_safety_wit_55 : test_neon_safety_wit_55.
Proof.
 unfold test_neon_safety_wit_55; left.
 intros params_pre output_pre input_pre batch_pre Init L W input batch retval; intros.
 subst batch retval.
 rewrite Z.sub_0_r in *.
 prop_apply (CharArray.full_Zlength input_pre (batch_pre+15) L); Intros.
 prop_apply (rs_char_Forall input_pre (batch_pre+15) L); Intros.
 assert (E:n_vaddvq_s32 W=rs_prefix L batch_pre).
 { apply rs_wide_result; try assumption; lia. }
 rewrite E.
 pose proof (rs_prefix_bound L batch_pre ltac:(lia) ltac:(assumption)).
 unfold rs_c004 in *.
 entailer!; lia.
Qed.
Print Assumptions proof_of_test_neon_safety_wit_55.
