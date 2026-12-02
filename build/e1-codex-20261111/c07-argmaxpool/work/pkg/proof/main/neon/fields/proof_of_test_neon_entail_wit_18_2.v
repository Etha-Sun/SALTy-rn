From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonVCSupport NeonStructs NeonScanTactic NeonTail.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _=>left;vc_intros| |-forall _,_=>intro;vc_intros| _=>idtac end.
Lemma checked : test_neon_entail_wit_18_2.
Proof. unfold test_neon_entail_wit_18_2;right;intros.
unfold a_half,a_tail2;assert(Hbit:(Z.land c 2 =? 0)=true)by(apply Z.eqb_eq;assumption);rewrite Hbit.
subst pooling_elements channels.
rewrite ?a_rep_add_one,?Z.sub_0_r;
 try change(sizeof(UINT))with 4;try change(sizeof(FLOAT))with 4;
 try change(2-2)with 0;try change(4-4)with 0;try change(1-1)with 0;
 rewrite ?UIntArray.undef_full_empty,?FloatArray.undef_full_empty,?UCharArray.undef_full_empty;
 entailer_with ltac:(lia||assumption||prove_a_regs);try(f_equal;intuition lia). Qed.
