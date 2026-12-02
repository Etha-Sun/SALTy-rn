From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Geometry Arith.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.

Ltac xt_entry_bases W H Si So Pi Po :=
  let Gi:=fresh "Hinput_geometry" in let Go:=fresh "Houtput_geometry" in
  pose proof (xt_input_geometry W H Si W H Pi
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia)) as Gi;
  pose proof (xt_column_geometry W H So 0 0 1 Po
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)) as Go;
  let Hpi:=fresh "HPI_mod" in let Hpo:=fresh "HPO_mod" in
  destruct Gi as [_ [_ Hpi]];destruct Go as [_ [_ Hpo]];
  replace (Pi+8*((W+1)/2-(W+1)/2)+(H-H)*Si) with Pi in Hpi by ring;
  replace (Pi+4*(2*((W+1)/2-(W+1)/2)+(H-H)*(Si/4))) with Pi in Hpi by ring;
  replace (Po+0*So+4*0) with Po in Hpo by ring;
  replace (Po+4*(0*(So/4)+0)) with Po in Hpo by ring.

Ltac xt_entry_mod :=
  vc_sz;
  repeat match goal with
  | E : ?v=xt_rd _ _ |- _ => is_var v;subst v
  end;
  vc_ok_goal;
  try solve [exfalso;lia];
  vc_ulnorm;
  repeat rewrite ?Z.mul_0_l,?Z.mul_0_r,?Z.add_0_l,?Z.add_0_r;
  repeat match goal with
  | E: unsigned_last_nbits ?p 64 = ?p |- context [unsigned_last_nbits ?p 64] => rewrite E
  end;
  first [reflexivity | f_equal;ring].

Ltac xt_pointer_ring :=
  vc_sz;
  repeat match goal with
  | E : ?v = unsigned_last_nbits ?a 64 |- context [ ?v ] => is_var v;rewrite E
  | E : ?v = 8 |- context [ ?v ] => is_var v;rewrite E
  end;
  vc_ulnorm;first [reflexivity | f_equal;ring].

Ltac xt_drop_duplicates := repeat match goal with H1:?T,H2:?T |- _ => clear H2 end.
