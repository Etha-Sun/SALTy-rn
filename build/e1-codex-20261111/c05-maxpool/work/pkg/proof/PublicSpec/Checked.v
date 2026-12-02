(* Modular caller proof only. The two kernel contracts must each be linked
   to a checked complete C body before any whole-kernel verdict is possible. *)
From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import C031 ProgramEq.
From PublicSpec Require Import spec_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Module Checked : VC_Correct.
Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1;intros;entailer!. Qed.
Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1;right;intros;rewrite mp_complete_idempotent;entailer!.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure;intros;entailer!. Qed.
Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof.
  unfold equivalent_partial_solve_wit_1;intro Hpure;
    unfold equivalent_partial_solve_wit_1_aux;intros;entailer!.
Qed.
Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof. unfold equivalent_partial_solve_wit_2_pure;intros;entailer!. Qed.
Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof.
  unfold equivalent_partial_solve_wit_2;intro Hpure;
    unfold equivalent_partial_solve_wit_2_aux;intros;entailer!.
Qed.
End Checked.
Print Assumptions Checked.proof_of_equivalent_safety_wit_1.
Print Assumptions Checked.proof_of_equivalent_return_wit_1.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_1_pure.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_1.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_2_pure.
Print Assumptions Checked.proof_of_equivalent_partial_solve_wit_2.
