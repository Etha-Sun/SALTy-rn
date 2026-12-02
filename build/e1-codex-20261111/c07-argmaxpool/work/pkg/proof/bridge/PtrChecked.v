From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From PtrStrategy Require Import ptr_array_strategy_proof.
From PtrProof Require Import read_pointer_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma checked_return : read_first_return_wit_1.
Proof. unfold read_first_return_wit_1;intros;entailer!. Qed.
Lemma checked_read : read_first_partial_solve_wit_1.
Proof.
 unfold read_first_partial_solve_wit_1;intros.
 sep_apply (PtrArray.full_split_to_missing_i input_pre 0 n P 0);[|lia].
 unfold StorePtrAsElement.storeA. simpl. rewrite Z.add_0_r. entailer!.
Qed.
Module Checked : read_pointer_goal.VC_Correct.
Include ptr_array_strategy_proof.
Definition proof_of_read_first_return_wit_1 := checked_return.
Definition proof_of_read_first_partial_solve_wit_1 := checked_read.
End Checked.
