(* Comparator observations from the proved generic body postconditions. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Witness Require Import SymbolicData Numerical.
From C04Rvv Require Import ComparatorPoint ComparatorFacts OutputRead.
Local Open Scope Z_scope.
Lemma sym_owned_point : forall t W,
 output_owned W(t+20480)12 36 4 0 3 3->NoDup W/\In(t+20480+16)W.
Proof.
 intros t W[Hnd HW];split;[exact Hnd|].
 replace(t+20480+16)with(t+20480+0*36+1*12+4*1)by ring;apply HW;lia.
Qed.
Lemma sym_A_readable : forall t a b W O OA,
 (t=0\/t=65536\/t=131072)->output_owned W(t+20480)12 36 4 0 3 3->
 state_related OA(sym_A t a b O)->exists x,
 output_readable W OA(t+20480)4 x/\fp_related x(fp32_of_bits 0)/\~fp32_eq x(fp32_of_bits 1065353216).
Proof.
 intros t a b W O OA Ht HW HA;destruct(sym_owned_point t W HW)as[Hnd HP].
 specialize(HA(t+20480+16));unfold state_related in HA.
 rewrite sym_A_cell in HA by exact Ht;destruct(OA(t+20480+16))as[x|]eqn:HE;[|contradiction].
 exists x;split;[unfold output_readable;repeat split;assumption|].
 split;[exact HA|apply comparator_disequality;exact HA].
Qed.
Lemma sym_B_readable : forall t a b W O,
 (t=0\/t=65536\/t=131072)->output_owned W(t+20480)12 36 4 0 3 3->
 output_readable W(sym_B t a b O)(t+20480)4(fp32_of_bits 1065353216).
Proof.
 intros t a b W O Ht HW;destruct(sym_owned_point t W HW)as[Hnd HP].
 unfold output_readable;split;[exact Hnd|];split;[exact HP|apply sym_B_cell;exact Ht].
Qed.
Definition sym_sequential t a b O OA OB :=
 state_related OA(sym_A t a b O)/\OB=sym_B t a b OA/\~state_related OA OB.
Lemma sym_sequential_posts : forall t a b O OA,
 (t=0\/t=65536\/t=131072)->state_related OA(sym_A t a b O)->
 sym_sequential t a b O OA(sym_B t a b OA).
Proof.
 intros t a b O OA Ht HA;split;[exact HA|];split;[reflexivity|].
 specialize(HA(t+20480+16));unfold state_related in HA.
 rewrite sym_A_cell in HA by exact Ht;destruct(OA(t+20480+16))as[x|]eqn:HE;[|contradiction].
 intro HB;specialize(HB(t+20480+16));unfold state_related in HB.
 rewrite HE,sym_B_cell in HB by exact Ht;apply(comparator_disequality x HA).
 destruct HB as[HEq|[_ Hnan]];[exact HEq|vm_compute in Hnan;discriminate].
Qed.
Print Assumptions sym_A_readable.
Print Assumptions sym_B_readable.
Print Assumptions sym_sequential_posts.
