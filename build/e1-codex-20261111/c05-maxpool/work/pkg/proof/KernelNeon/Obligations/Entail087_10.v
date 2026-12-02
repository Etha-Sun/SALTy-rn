From KernelNeon Require Import kernel_goal Tactics VectorFacts.
From MaxPool Require Import KernelWrite WindowFacts PassFacts KernelFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_87_10 : test_neon_entail_wit_87_10.
Proof.
 unfold test_neon_entail_wit_87_10;right;k_intro;rename g_2 into gold.
 change sizeof(FLOAT)with(4:Z)in *.
 assert(HcCases:c=0\/c=1\/c=2\/c=3)by lia.
 assert(Hc:c=0).
 { destruct HcCases as[Hc|[Hc|[Hc|Hc]]];subst c;
 repeat match goal with H:Z.land _ _ =0 |- _=>progress cbv in H
 |H:Z.land _ _ <>0 |- _=>progress cbv in H end;try contradiction;lia. }
 subst c;Exists (gold+1).
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 assert(Hg:gold+1<=mp_extra_groups kernel_elements_pre).
 { pose proof(proj2(mp_k_after_finished kernel_elements_pre gold HK ltac:(lia)))as HH;
 match goal with Hk:k=mp_k_after kernel_elements_pre gold |- _=>assert(mp_k_after kernel_elements_pre gold<>0)by lia end;lia. }
 rewrite mp_k_after_step.
 match goal with Hk:k=mp_k_after kernel_elements_pre gold |- _=>rewrite <-Hk end.
 unfold mp_remaining;
 assert(Ek:(9<?k)=false)by(apply Z.ltb_ge;lia);rewrite Ek.
 rewrite Z.sub_0_r,mp_pass_partial_full by lia.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_87_10.
