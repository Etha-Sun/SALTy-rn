(* The comparator's explicit disequality follows from the public A observation. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import FloatLib.
From C04Spec Require Import Model.
From C04Rvv Require Import ComparatorPoint.
Local Open Scope Z_scope.
Lemma comparator_disequality : forall a,fp_related a(fp32_of_bits 0) ->
 ~fp32_eq a(fp32_of_bits 1065353216).
Proof.
 intros a HA HE;apply(zero_related_excludes_one a HA);left;exact HE.
Qed.
Print Assumptions comparator_disequality.
