(* Multiplicand exchange is observed up to NaN, as in the public model. *)
From Coq Require Import ZArith Bool Lia Ring.
From NeonLib Require Import NeonLib NeonLibFacts.
Local Open Scope Z_scope.
Definition bits_related (x y:Z) := x=y \/ (isnan x=true /\ isnan y=true).
Lemma snan_nan : forall x, issnan x=true -> isnan x=true.
Proof. intros; unfold issnan in H; apply andb_true_iff in H; tauto. Qed.
Lemma fma_swap_related : forall a x y,
 0<=x<4294967296 -> 0<=y<4294967296 ->
 bits_related (nl_fma a x y) (nl_fma a y x).
Proof.
 intros a x y Hx Hy.
 assert (HI: (isinf x && iszero y || iszero x && isinf y)=
             (isinf y && iszero x || iszero y && isinf x)).
 { destruct (isinf x),(isinf y),(iszero x),(iszero y); reflexivity. }
 unfold bits_related,nl_fma.
 destruct (issnan a) eqn:HSa; [left;reflexivity|].
 destruct (issnan x) eqn:HSx; destruct (issnan y) eqn:HSy.
 - right; split; apply isnan_quiet; try assumption; apply snan_nan; assumption.
 - left; reflexivity.
 - left; reflexivity.
 - rewrite <- HI.
   destruct (isnan a) eqn:HNa; [left;reflexivity|].
   cbn [andb].
   destruct (isnan x) eqn:HNx; destruct (isnan y) eqn:HNy.
   + right; split; assumption.
   + left; reflexivity.
   + left; reflexivity.
   + left.
     replace (xorb (fsgn y) (fsgn x)) with (xorb (fsgn x) (fsgn y)) by apply xorb_comm.
     replace (isinf y || isinf x) with (isinf x || isinf y) by apply orb_comm.
     replace (iszero y || iszero x) with (iszero x || iszero y) by apply orb_comm.
     destruct (fin_me x) as [mx ex]; destruct (fin_me y) as [my ey]; destruct (fin_me a) as [ma ea].
     replace (my*mx) with (mx*my) by ring.
     replace (ey+ex) with (ex+ey) by ring.
     reflexivity.
Qed.
Print Assumptions fma_swap_related.
