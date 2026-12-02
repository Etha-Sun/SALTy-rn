(* Tactic helpers of the x24 unit: group / row geometry facts for the non-linear products. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvStride XtX86Aux.
From XtLibG24 Require Import XtX24Defs XtX24Geo.
Local Open Scope Z_scope.

(* facts for every group variable G that has the hypothesis 4 * G < BW in the context (the hypothesis is replaced by G * 4 < BW afterwards, so that the loop ends) *)
Ltac gfs :=
  repeat match goal with Hg : 4 * ?G < ?BW |- _ =>
         pose proof (xt_last24_grp G BW ltac:(lia) Hg);
         pose proof (xt_last24_ge BW ltac:(lia));
         let H2 := fresh "Hg4" in assert (H2 : G * 4 < BW) by lia; clear Hg end.


(* evaluation of literal bit operations / quotients (after bh has been replaced by 1, 2 or 3) *)
Ltac is_lit z := match z with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac vc_num :=
  repeat match goal with
  | |- context [Z.land ?a ?b] => is_lit a; is_lit b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v
  | H : context [Z.land ?a ?b] |- _ => is_lit a; is_lit b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v in H
  | |- context [Z.quot ?a ?b] => is_lit a; is_lit b; let v := eval vm_compute in (Z.quot a b) in change (Z.quot a b) with v
  | H : context [Z.quot ?a ?b] |- _ => is_lit a; is_lit b; let v := eval vm_compute in (Z.quot a b) in change (Z.quot a b) with v in H
  | |- context [Z.rem ?a ?b] => is_lit a; is_lit b; let v := eval vm_compute in (Z.rem a b) in change (Z.rem a b) with v
  | H : context [Z.rem ?a ?b] |- _ => is_lit a; is_lit b; let v := eval vm_compute in (Z.rem a b) in change (Z.rem a b) with v in H
  end.

