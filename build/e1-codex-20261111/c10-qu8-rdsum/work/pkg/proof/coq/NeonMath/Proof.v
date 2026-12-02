From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonMath Require Import Model.
From NeonMathVC Require Import math_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module Final <: VC_Correct.
Lemma proof_of_min_return_wit_1 : min_return_wit_1.
Proof. unfold min_return_wit_1;left;intros;unfold n_min;rewrite Z.min_r by lia;entailer!. Qed.
Lemma proof_of_min_return_wit_2 : min_return_wit_2.
Proof. unfold min_return_wit_2;left;intros;unfold n_min;rewrite Z.min_l by lia;entailer!. Qed.
Lemma proof_of_doz_safety_wit_1 : doz_safety_wit_1.
Proof. unfold doz_safety_wit_1;intros;entailer!. Qed.
Lemma proof_of_doz_return_wit_1 : doz_return_wit_1.
Proof. unfold doz_return_wit_1;left;intros;unfold n_doz;rewrite Z.max_l by lia;entailer!. Qed.
Lemma proof_of_doz_return_wit_2 : doz_return_wit_2.
Proof. unfold doz_return_wit_2;left;intros;unfold n_doz;rewrite Z.max_r by lia;entailer!. Qed.
End Final.
Print Assumptions Final.proof_of_min_return_wit_1.
Print Assumptions Final.proof_of_min_return_wit_2.
Print Assumptions Final.proof_of_doz_safety_wit_1.
Print Assumptions Final.proof_of_doz_return_wit_1.
Print Assumptions Final.proof_of_doz_return_wit_2.
