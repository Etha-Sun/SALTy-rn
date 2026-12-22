From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From C24 Require Import Model.
Local Open Scope Z_scope.
(* R-000: lane-wise bit equality, or both NaN. Unchanged from the original observation relation. *)
Definition outputs_related (n : Z) (L R : list fp32) : Prop :=
 Zlength L = n /\ Zlength R = n /\ forall i, 0 <= i < n ->
 nan_eqv (bits32 (Znth i L (of32 0))) (bits32 (Znth i R (of32 0))).
Lemma related_outputs : forall n X Y, 0 <= n -> sqrt_related n X Y ->
 outputs_related n Y (sqrt_values n X).
Proof.
 intros n X Y Hn [HY HP]. split;[exact HY|]. split;[apply sqrt_values_length;assumption|].
 intros i Hi. unfold sqrt_values. rewrite Znth_vgen by lia.
 rewrite bits32_of32 by (unfold rv_fsqrt;apply bits32_range). apply HP;assumption.
Qed.
