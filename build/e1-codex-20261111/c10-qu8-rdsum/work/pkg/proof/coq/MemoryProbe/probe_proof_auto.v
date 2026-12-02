From Coq Require Import ZArith Lia String List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qu8Rdsum Require Import ArrayWindow.
From Layout128 Require Import Layout.
From WindowProbe Require Import probe_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string_scope.

Lemma proof_of_borrow_return_wit_1 : borrow_return_wit_1.
Proof. unfold borrow_return_wit_1;intros;apply derivable1_refl. Qed.
Lemma proof_of_borrow_partial_solve_wit_1_pure : borrow_partial_solve_wit_1_pure.
Proof. unfold borrow_partial_solve_wit_1_pure;intros;entailer!. Qed.
Lemma proof_of_borrow_partial_solve_wit_1 : borrow_partial_solve_wit_1.
Proof.
 unfold borrow_partial_solve_wit_1,borrow_partial_solve_wit_1_aux.
 intros _ n p m0 Hp Hn Hup Hw.
 unfold UndefStructPredvuint8m2_t.
 sep_apply (rd_read_extract m0 p n Hn Hw).
 csimpl. entailer!.
Qed.
Print Assumptions proof_of_borrow_return_wit_1.
Print Assumptions proof_of_borrow_partial_solve_wit_1_pure.
Print Assumptions proof_of_borrow_partial_solve_wit_1.
