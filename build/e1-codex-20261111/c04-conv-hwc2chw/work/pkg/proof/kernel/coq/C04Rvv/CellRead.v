(* Borrow and restore one initialized scalar from the existing read-only map. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model Memory.
Import Snaive_C_Rules64.
Local Open Scope sac.
Definition b_cell_loan F p : Assertion := “ present F p ” && ro_data(pop F p).
Lemma scalar_cell_lend : forall F p,present F p ->
 ro_data F |-- (p # Float |-> get F p) ** b_cell_loan F p.
Proof. intros;destruct(ro_pop F p H) as [HF HB];sep_apply HF;unfold b_cell_loan;entailer!. Qed.
Lemma scalar_cell_return : forall F p,
 b_cell_loan F p ** (p # Float |-> get F p) |--ro_data F.
Proof. intros;unfold b_cell_loan;Intros;destruct(ro_pop F p H) as [HF HB];sep_apply HB;entailer!. Qed.
Print Assumptions scalar_cell_lend.
Print Assumptions scalar_cell_return.
