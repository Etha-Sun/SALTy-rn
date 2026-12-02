From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From C32 Require Import Reduction NeonSum RvvSum.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac rvv_empty_tails :=
 repeat multimatch goal with
 | H : Zlength ?T = ?z |- _ =>
   is_var T;
   let E := fresh "Hempty" in
   assert (E:T=[]) by (apply length_zero_iff_nil;rewrite Zlength_correct in H;lia);
   subst T
 end;
 rewrite ?app_nil_r in *.
Ltac rvv_sizes := cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
Ltac rvv_positive_literal p :=
 lazymatch p with xH => idtac | xO ?q => rvv_positive_literal q | xI ?q => rvv_positive_literal q end.
Ltac rvv_z_literal z :=
 lazymatch z with Z0 => idtac | Z.pos ?p => rvv_positive_literal p | Z.neg ?p => rvv_positive_literal p end.
Ltac rvv_compute_constant t :=
 let z := eval vm_compute in t in progress change t with z in *.
Ltac rvv_constants :=
 repeat multimatch goal with
 | H : context[Z.mul ?a ?b] |- _ => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.mul a b)
 | |- context[Z.mul ?a ?b] => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.mul a b)
 | H : context[Z.add ?a ?b] |- _ => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.add a b)
 | |- context[Z.add ?a ?b] => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.add a b)
 | H : context[Z.sub ?a ?b] |- _ => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.sub a b)
 | |- context[Z.sub ?a ?b] => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.sub a b)
 | H : context[Z.quot ?a ?b] |- _ => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.quot a b)
 | |- context[Z.quot ?a ?b] => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.quot a b)
 | H : context[Z.rem ?a ?b] |- _ => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.rem a b)
 | |- context[Z.rem ?a ?b] => rvv_z_literal a; rvv_z_literal b; rvv_compute_constant (Z.rem a b)
 end.
