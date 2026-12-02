From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From C29 Require Import ClampMemory.
Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope Z_scope.
(* As in W13/W19: abstract the same list term on both sides before spatial matching. *)
Ltac c29_abs_arrays := repeat multimatch goal with
 | |- context[UCharArray.full ?p ?n ?v] =>
   tryif is_var v then fail else
     let a := fresh "lanes" in set (a := v) in *; clearbody a
 | |- context[UIntArray.full ?p ?n ?v] =>
   tryif is_var v then fail else
     let a := fresh "lanes" in set (a := v) in *; clearbody a
 | |- context[UShortArray.full ?p ?n ?v] =>
   tryif is_var v then fail else
     let a := fresh "lanes" in set (a := v) in *; clearbody a
 | |- context[CharArray.full ?p ?n ?v] =>
   tryif is_var v then fail else
     let a := fresh "bytes" in set (a := v) in *; clearbody a
 end.

Ltac c29_eval_bits :=
 repeat match goal with H : context[Z.land ?x ?y] |- _ =>
   let z := eval vm_compute in (Z.land x y) in
   progress replace (Z.land x y) with z in H by reflexivity
 end;
 repeat match goal with |- context[Z.land ?x ?y] =>
   let z := eval vm_compute in (Z.land x y) in
   progress replace (Z.land x y) with z by reflexivity
 end.
Ltac c29_small_bits := match goal with
 | Hlo : 0 <= ?b, Hhi : ?b < 8 |- _ =>
   let E := fresh "Hcases" in
   assert (b=0 \/ b=1 \/ b=2 \/ b=3 \/ b=4 \/ b=5 \/ b=6 \/ b=7) as E by lia;
   destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst b;
   c29_eval_bits; try lia
 end.
Ltac c29_empty_char := repeat multimatch goal with
 | |- context[CharArray.undef_full ?p ?n] =>
   let H := fresh "Hempty" in assert (n = 0) as H by lia;
   rewrite H; rewrite CharArray.undef_full_empty; clear H
 end.
