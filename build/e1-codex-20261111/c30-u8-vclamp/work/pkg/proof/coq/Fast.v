From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
(* fsep_apply is reused from W13's vtanh_head.v. *)
Ltac fsep_apply H :=
  (let h := fresh "Hlemma" in pose proof H as h;
   set_String_name;
   let rec find_lemmapre_rec h :=
    (lazymatch type of h with
     | forall x:?T, _ => lazymatch type of T with
                         | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                         | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                         end
     | ?T -> _ => lazymatch type of T with
                  | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                  | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                  end
     | ?P |-- ?Q => match type of h with
                    | ?P |-- _ => let L := (sepconlistasrts P) in sep_apply_L L h; clear h
                    end
     | ?P --||-- ?Q => find_lemmapre_rec (P |-- Q)
     end) in find_lemmapre_rec h) ; sepcon_assoc_change ; subst_all_strings.


Ltac c30_forget := repeat match goal with
 | |- context [UCharArray.mixed_full ?p ?n ?l] => let R := fresh "R" in set (R := UCharArray.mixed_full p n l) in *; clearbody R
 | |- context [UCharArray.full ?p ?n ?l] => let R := fresh "R" in set (R := UCharArray.full p n l) in *; clearbody R
 | |- context [UCharArray.undef_full ?p ?n] => let R := fresh "R" in set (R := UCharArray.undef_full p n) in *; clearbody R
 | |- context [UShortArray.full ?p ?n ?l] => let R := fresh "R" in set (R := UShortArray.full p n l) in *; clearbody R
 | |- context [UShortArray.undef_full ?p ?n] => let R := fresh "R" in set (R := UShortArray.undef_full p n) in *; clearbody R
 | |- context [UIntArray.full ?p ?n ?l] => let R := fresh "R" in set (R := UIntArray.full p n l) in *; clearbody R
 | |- context [UIntArray.undef_full ?p ?n] => let R := fresh "R" in set (R := UIntArray.undef_full p n) in *; clearbody R
 end.
Ltac c30_overwrite := repeat lazymatch goal with
 | |- ?P |-- ?Q => multimatch P with context [UCharArray.full ?p ?n ?l] =>
   lazymatch Q with context [UCharArray.undef_full p n] => fsep_apply (UCharArray.full_to_undef_full p n l) end
 end end.

(* Preserve expression trees as opaque values before address simplification. *)
Ltac c30_list_abs := repeat multimatch goal with
 | |- context [UCharArray.mixed_full ?p ?n ?l] =>
   tryif is_var l then fail else let V := fresh "Vabs" in set (V := l) in *;clearbody V
 | |- context [UCharArray.full ?p ?n ?l] =>
   tryif is_var l then fail else let V := fresh "Vabs" in set (V := l) in *;clearbody V
 | |- context [UShortArray.full ?p ?n ?l] =>
   tryif is_var l then fail else let V := fresh "Vabs" in set (V := l) in *;clearbody V
 | |- context [UIntArray.full ?p ?n ?l] =>
   tryif is_var l then fail else let V := fresh "Vabs" in set (V := l) in *;clearbody V
 end.
