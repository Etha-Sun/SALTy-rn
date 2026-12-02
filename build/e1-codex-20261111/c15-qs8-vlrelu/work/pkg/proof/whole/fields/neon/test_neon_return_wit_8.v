From NeonLib Require Import NeonLib.
From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts SemanticFacts ListFacts FastApply Packing.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_return_wit_8 : test_neon_return_wit_8.
Proof.
 unfold test_neon_return_wit_8. left. intros.
 subst batch. char_width. subst input output.
 replace (0-PM) with (-PM) by lia. replace (0-NM) with (-NM) by lia.
 fold (qlr_vec(win_get (batch_pre-0)8 A)ZP PM NM OZ).
 repeat rewrite Z.sub_diag. repeat rewrite Z.sub_0_r.
 repeat rewrite CharArray.undef_full_empty. repeat rewrite UCharArray.undef_full_empty.
 repeat lazymatch goal with |- ?P |-- ?Q =>
  match P with context[UCharArray.full ?p ?n ?L] =>
   fsep_apply (uchar_full_to_char p n L) end end.
 entailer!. Qed.
Print Assumptions proof_of_test_neon_return_wit_8.
