From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import C031.
From AddressC031 Require Import address_c031_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Module Checked : VC_Correct.
Lemma proof_of_address_A_return_wit_1 : address_A_return_wit_1.
Proof.
  unfold address_A_return_wit_1; right; intros.
  unfold mp_u64,derivable1,andp,coq_prop.
  intros m [HT HE]; split; [reflexivity|exact HE].
Qed.
Lemma proof_of_address_B_return_wit_1 : address_B_return_wit_1.
Proof.
  unfold address_B_return_wit_1; right; intros; subst P D.
  unfold derivable1,andp,coq_prop.
  intros m [HT HE]; split; [|exact HE].
  change (p_pre+delta_pre*1=mp_u64(p_pre+delta_pre)).
  rewrite Z.mul_1_r; symmetry; apply mp_c031_u64; assumption.
Qed.
End Checked.
Print Assumptions Checked.proof_of_address_A_return_wit_1.
Print Assumptions Checked.proof_of_address_B_return_wit_1.
