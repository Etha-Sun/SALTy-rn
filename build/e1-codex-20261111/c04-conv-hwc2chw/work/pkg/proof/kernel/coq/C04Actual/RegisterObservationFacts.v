From Coq Require Import ZArith List.
From C04Actual Require Import RegisterObservation.
Local Open Scope Z_scope.
Lemma reg_observes_ext : forall X f g,
 reg_observes X f -> (forall j,0<=j<4 -> f j=g j) -> reg_observes X g.
Proof.
 intros X f g [HX [HO HR]] HE;split;[exact HX|];split;intros j Hj;rewrite <- HE by exact Hj;auto.
Qed.
Print Assumptions reg_observes_ext.
