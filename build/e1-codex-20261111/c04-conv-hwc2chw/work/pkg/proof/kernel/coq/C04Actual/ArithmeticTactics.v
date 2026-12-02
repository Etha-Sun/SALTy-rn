(* Explicit division equations for the remaining integer call conditions. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Ltac literal_div_facts :=
 repeat match goal with
 | |- context[Z.div ?a ?b] =>
  first [unify b 2 | unify b 4 | unify b 8 | unify b 16];
  let q:=fresh "quotient" in let r:=fresh "remainder" in
  set (q:=a/b) in *; set (r:=a mod b) in *;
  let E:=fresh "division" in let B:=fresh "remainder_bounds" in
  assert (E:a=b*q+r) by (apply Z.div_mod; lia);
  assert (B:0<=r<b) by (apply Z.mod_pos_bound; lia);
  clearbody q r
 end.
Ltac scalar_arithmetic :=
 repeat rewrite Z.quot_div_nonneg in * by lia;
 literal_div_facts; lia.
