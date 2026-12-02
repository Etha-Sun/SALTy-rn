From Coq Require Import ZArith Lia List String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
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


Ltac forget_rhs := repeat lazymatch goal with
 | |- ?P |-- ?Q =>
 first [match Q with context[UShortArray.undef_full ?p ?n] =>
           match P with context[UShortArray.full p n ?V] =>
              fsep_apply (UShortArray.full_to_undef_full p n V) end end
       |match Q with context[UCharArray.undef_full ?p ?n] =>
           match P with context[UCharArray.full p n ?V] =>
              fsep_apply (UCharArray.full_to_undef_full p n V) end end]
 end.
Ltac char_width := let H:=fresh "Hsz" in assert(H:sizeof(CHAR)=1)by reflexivity; rewrite H in *; repeat rewrite Z.mul_1_r in *.
Ltac split_rhs := repeat lazymatch goal with
 | |- ?P |-- ?Q =>
 first [match Q with context[CharArray.undef_full ?p ?n] =>
        match P with context[CharArray.undef_full p ?m] =>
         first [constr_eq n m;fail 1|fsep_apply(CharArray.undef_full_split_to_undef_full p n m ltac:(lia))]
        end end
       |match Q with context[UCharArray.undef_full ?p ?n] =>
        match P with context[UCharArray.undef_full p ?m] =>
         first [constr_eq n m;fail 1|fsep_apply(UCharArray.undef_full_split_to_undef_full p n m ltac:(lia))]
        end end]
 end.
Ltac preprocess_light := intros; poly_store_unfold; Rename pre_process_pure.
Ltac undef_address_refl := first[
 lazymatch goal with |- UCharArray.undef_full ?a ?n |-- UCharArray.undef_full ?b ?m =>
  replace b with a by lia;replace m with n by lia;apply derivable1_refl end |
 lazymatch goal with |- CharArray.undef_full ?a ?n |-- CharArray.undef_full ?b ?m =>
  replace b with a by lia;replace m with n by lia;apply derivable1_refl end].
Ltac rhs_pures := repeat lazymatch goal with
 | |- ?R |-- “ ?P ” && ?Q => apply(coq_prop_andp_right P);[|first[assumption|lia]]
 end.
Ltac direct_cancel := set_String_name;rhs_pures;sepcon_assoc_change;sepcon_cancel.
Ltac rhs_pures2 := lazymatch goal with
 | |- ?R |-- ?P && ?Q => apply _derivable1_andp_intros;rhs_pures2
 | |- ?R |-- “ ?P ” => apply(derivable1s_coq_prop_r P);first[assumption|lia]
 | _ => idtac
 end.
Ltac direct_cancel2 := set_String_name;rhs_pures2;sepcon_assoc_change;sepcon_cancel.
