From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts PassFacts KernelFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_44_10 : test_neon_entail_wit_44_10.
Proof.
 unfold test_neon_entail_wit_44_10;right;k_intro;idtac.
 change sizeof(FLOAT)with(4:Z)in *.
 assert(HcCases:first_c=0\/first_c=1\/first_c=2\/first_c=3)by lia.
 assert(Hc:first_c=0).
 { destruct HcCases as[Hc|[Hc|[Hc|Hc]]];subst first_c;
 repeat match goal with H:Z.land _ _ =0 |- _=>progress cbv in H
 |H:Z.land _ _ <>0 |- _=>progress cbv in H end;try contradiction;lia. }
 subst first_c;Exists 0.
 pose proof(mp_extra_groups_nonnegative kernel_elements_pre)as Hextra.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 rewrite mp_k_after_initial;unfold mp_remaining.
 assert(Ek:(9<?kernel_elements_pre)=false)by(apply Z.ltb_ge;lia);rewrite Ek.
 rewrite Z.sub_0_r,mp_pass_partial_full by lia.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_44_10.
