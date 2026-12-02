(* Link the exact public posts to the concrete comparator's initialized reads. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Rvv Require Import CounterexampleCells ComparatorFacts OutputRead.
Local Open Scope Z_scope.
Lemma witness_owned_point : forall W,
 output_owned W witness_output 12 36 4 0 3 3 ->NoDup W /\ In(witness_output+16)W.
Proof.
 intros W[Hnd HW];split;[exact Hnd|].
 replace(witness_output+16)with(witness_output+0*36+1*12+4*1)by ring;apply HW;lia.
Qed.
Lemma witness_A_readable : forall W O OA,
 output_owned W witness_output 12 36 4 0 3 3 ->state_related OA(witness_A_from O) ->
 exists a,output_readable W OA witness_output 4 a /\ fp_related a(fp32_of_bits 0) /\~fp32_eq a(fp32_of_bits 1065353216).
Proof.
 intros W O OA HW HA;destruct(witness_owned_point W HW)as[Hnd HP].
 destruct(witness_A_observed_cell O OA HA)as[a[HE Hzero]].
 exists a;split;[unfold output_readable;repeat split;assumption|].
 split;[exact Hzero|apply comparator_disequality;exact Hzero].
Qed.
Lemma witness_B_readable : forall W O,
 output_owned W witness_output 12 36 4 0 3 3 ->
 output_readable W(witness_B_from O)witness_output 4(fp32_of_bits 1065353216).
Proof.
 intros W O HW;destruct(witness_owned_point W HW)as[Hnd HP].
 unfold output_readable;split;[exact Hnd|];split;[exact HP|apply witness_B_cell_any].
Qed.
Definition sequential_witness O OA OB :=
 state_related OA(witness_A_from O) /\ OB=witness_B_from OA /\~state_related OA OB.
Lemma sequential_posts_distinguished : forall O OA,
 state_related OA(witness_A_from O) ->sequential_witness O OA(witness_B_from OA).
Proof.
 intros O OA HA;split;[exact HA|];split;[reflexivity|].
 destruct(witness_A_observed_cell O OA HA)as[a[HE Hzero]].
 intro HB;specialize(HB(witness_output+16));unfold state_related in HB.
 rewrite HE,witness_B_cell_any in HB;apply(comparator_disequality a Hzero).
 destruct HB as[HEq|[_ Hnan]];[exact HEq|vm_compute in Hnan;discriminate].
Qed.
Print Assumptions witness_owned_point.
Print Assumptions witness_A_readable.
Print Assumptions witness_B_readable.
Print Assumptions sequential_posts_distinguished.
