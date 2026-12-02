From Coq Require Import ZArith List String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
(* fsep_apply is reused from the approved W13 vtanh proof support.
   The lemma is kernel-checked after tactic execution; only the redundant
   unification pre-pass is omitted for fully applied separation lemmas. *)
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

(* Fully applied property lemmas need no evar-instantiation search either. *)
Ltac fprop_apply H :=
 (let h:=fresh "Hlemma" in pose proof H as h;
  set_String_name;
  try repeat rewrite <-logic_equiv_coq_prop_and in h;
  lazymatch type of h with
  | ?P |-- “ ?Q ” => let L:=(sepconlistasrts P)in prop_apply_L L h;clear h
  end);sepcon_assoc_change;subst_all_strings.
