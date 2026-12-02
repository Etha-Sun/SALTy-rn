From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From C22 Require Import Observation.
From C22Strategies Require Import scalar_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma scalar_strategy1_correctness : scalar_strategy1.
Proof.
 pre_process_default;subst q.
 prop_apply (FloatArray.full_Zlength p 1 l). Intros_p HL.
 sep_apply (array_to_scalar p l (fp32_of_bits 0)).
 Intros_r v. apply_sepcon_adjoint. Intros_p Hv. unfold same_bits in Hv. subst v.
 rewrite (Znth_indep l 0 (fp32_of_bits 0) __default_fp32) by lia. cancel.
Qed.
Lemma scalar_strategy2_correctness : scalar_strategy2.
Proof.
 pre_process_default;subst q.
 Intros_p Hl. subst l. apply scalar_to_array.
Qed.
