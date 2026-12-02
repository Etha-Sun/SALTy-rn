From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C25 Require Import KernelModel.
Import ListNotations.
Local Open Scope Z_scope.
Theorem spec_witness : exists X B : list fp32,
 Zlength X = 1 /\ Zlength B = 1 /\ no_nan X /\ no_nan B /\
 max_values 1 1 X B = max_values 0 1 X B.
Proof.
 exists [of32 0], [of32 0]. repeat split; try reflexivity.
 all: unfold no_nan; intros j Hj; change (0 <= j < 1) in Hj;
 assert (j=0) by lia; subst j; vm_compute; reflexivity.
Qed.
Print Assumptions spec_witness.
