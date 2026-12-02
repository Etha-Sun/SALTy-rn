From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From FloatIndirect Require Import InputMapping.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma entry_bounds : forall total p,
 8<=total ->Z.rem total 8=0 ->0<=p<=total ->Z.rem p 8=0 ->p<>0 ->
 0<=(total-p)÷8<total÷8.
Proof.
 intros total p HT HR HP HPR HNZ.
 pose proof(Z.quot_rem total 8 ltac:(lia));pose proof(Z.quot_rem p 8 ltac:(lia)).
 replace(total-p)with((total÷8-p÷8)*8)by lia.
 rewrite Z.quot_mul by lia;lia.
Qed.
Lemma remaining_geometry : forall total todo width,
 Z.rem total 4=0 ->0<=todo<=total ->Z.rem todo 4=0 ->0<=width ->4*width<=todo ->
 0<=(total-todo)÷4 /\ (total-todo)÷4+width<=total÷4 /\ total-todo=((total-todo)÷4)*4.
Proof.
 intros total todo width HT HD HR HW HB.
 pose proof(Z.quot_rem total 4 ltac:(lia));pose proof(Z.quot_rem todo 4 ltac:(lia)).
 assert(E:total-todo=(total÷4-todo÷4)*4)by lia.
 rewrite E,Z.quot_mul by lia;repeat split;lia.
Qed.
Lemma selected_zero : forall z off,selected_address z z off=z.
Proof. intros;unfold selected_address;destruct Z.eq_dec;congruence. Qed.
Lemma selected_no_offset : forall z e,selected_address e z 0=e.
Proof. intros;unfold selected_address;destruct Z.eq_dec;lia. Qed.
Lemma entry_cast : forall K z off entries refs blocks j,
 input_mapping K z off entries refs blocks ->0<=j<Zlength refs ->
 unsigned_last_nbits(Znth j entries 0)64=Znth j entries 0.
Proof.
 intros K z off entries refs blocks j [_ HM] HJ;specialize(HM j HJ).
 destruct HM as [[HE _] _];rewrite unsigned_last_nbits_eq;[reflexivity|unfold ptr_modulus in *;lia].
Qed.
