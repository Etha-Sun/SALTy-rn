(* Initialized output-cell loans preserve the complete original output map. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Join Require Import OutputMemory.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition output_readable (W:list Z) (O:OutState) (base i:Z) (a:fp32) : Prop :=
 NoDup W /\ In(base+4*i)W /\ O(base+4*i)=Some a.
Definition output_read_loan (W:list Z) (O:OutState) (p:Z) (a:fp32) : Assertion :=
 “ NoDup W /\ In p W /\ O p=Some a ” &&c04_output(remove Z.eq_dec p W)O.
Lemma lend_output_read : forall W O p a,
 NoDup W ->In p W ->O p=Some a ->
 out_data W O |--(p # Float |-> a) ** output_read_loan W O p a.
Proof.
 intros W O p a Hnd HP HE;rewrite output_model;unfold c04_output.
 pose proof(proj1(c04_cells_pop fp32 c04_output_cell W O p Hnd HP))as HL.
 rewrite HE in HL;cbn[c04_output_cell]in HL.
 sep_apply HL;unfold output_read_loan,c04_output;entailer!.
Qed.
Lemma return_output_read : forall W O p a,
 output_read_loan W O p a **(p # Float |-> a) |--out_data W O.
Proof.
 intros W O p a;unfold output_read_loan;Intros.
 match goal with HQ:NoDup W /\ In p W /\ O p=Some a |- _=>destruct HQ as[Hnd[HP HE]]end.
 rewrite output_model;unfold c04_output.
 pose proof(proj2(c04_cells_pop fp32 c04_output_cell W O p Hnd HP))as HR.
 rewrite HE in HR;cbn[c04_output_cell]in HR;sep_apply HR;entailer!.
Qed.
Print Assumptions lend_output_read.
Print Assumptions return_output_read.
