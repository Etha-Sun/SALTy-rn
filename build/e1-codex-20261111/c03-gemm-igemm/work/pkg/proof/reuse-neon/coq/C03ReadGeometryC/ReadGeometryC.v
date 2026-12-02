From Coq Require Import ZArith Lia.
From C03ReadGeometry Require Import ReadGeometry.
Local Open Scope Z_scope.
Lemma read_delta_geometry_C : forall base total todo width,
 0<=todo ->todo<=total ->Z.rem total 4=0 ->Z.rem todo 4=0 ->4*width<=todo ->
 0<=Z.quot(base+total-todo-base)4 /\
 Z.quot(base+total-todo-base)4+width<=Z.quot total 4 /\
 base+total-todo=base+Z.quot(base+total-todo-base)4*4.
Proof.
 intros base total todo width Hr Hrt Ht Hrem Hw.
 rewrite Z.rem_mod_nonneg in Ht,Hrem by lia.
 repeat rewrite Z.quot_div_nonneg by lia.
 apply read_delta_geometry;assumption.
Qed.
Set Printing All.
Print Assumptions read_delta_geometry_C.
