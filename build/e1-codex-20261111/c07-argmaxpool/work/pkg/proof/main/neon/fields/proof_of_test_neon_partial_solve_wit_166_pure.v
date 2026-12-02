From Coq Require Import ZArith Bool List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Import NeonVCSupport NeonStructs NeonScanTactic NeonTail.
From MainNeon Require Import neon_goal.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Ltac vc_intros := lazymatch goal with | |- _ |-- _ => idtac | |- _ \/ _=>left;vc_intros| |-forall _,_=>intro;vc_intros| _=>idtac end.
Lemma checked : test_neon_partial_solve_wit_166_pure.
Proof. unfold test_neon_partial_solve_wit_166_pure;vc_intros;
 try unfold UndefStructPredfloat32x4_t;try unfold UndefStructPredfloat32x2_t;try unfold UndefStructPreduint32x4_t;try unfold UndefStructPreduint32x2_t;
 try change(sizeof(PTR))with 8;try change(sizeof(FLOAT))with 4;try change(sizeof(UINT))with 4;
 pose proof(a_tail2_bounds c ltac:(lia))as Htail. subst pooling_elements channels. rewrite ?a_rep_add_one;
 entailer_with ltac:(lia||assumption||prove_a_regs). all: intuition lia.
Qed.
