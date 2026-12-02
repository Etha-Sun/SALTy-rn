From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From ArgmaxPool Require Export CursorSupport ScanFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma ptr_value_replace : forall p v v',v=v'->store_ptr p v=store_ptr p v'.
Proof. intros;subst;reflexivity. Qed.
Ltac normalize_cell_value l r :=
 lazymatch r with
 | norm_asrt (store_ptr ?p ?v)=>
   lazymatch l with
   | nil=>idtac
   | cons(norm_asrt(store_ptr ?p2 ?v2)) ?tail=>
     first [constr_eq p p2;
       first [constr_eq v v2 |
        let HE:=constr:(ltac:(lia) : v2=v) in rewrite (ptr_value_replace p v2 v HE)]
       |normalize_cell_value tail r]
   | cons _ ?tail=>normalize_cell_value tail r
   end
 | _=>idtac
 end.
Ltac normalize_cell_values_rec l r :=
 lazymatch r with nil=>idtac|cons ?x ?xs=>normalize_cell_value l x;normalize_cell_values_rec l xs end.
Ltac normalize_cell_values :=
 match goal with |-?P|--?Q=>let l:=All_listasrts P in let r:=All_listasrts Q in normalize_cell_values_rec l r end.
Ltac close_pure_and_frame_math :=
 lazymatch goal with
 | |- _ |-- ?P && ?Q=>apply _derivable1_andp_intros;[close_pure_and_frame_math|close_pure_and_frame_math]
 | |- _ |-- “ ?P ”=>apply pure_right;first[assumption|reflexivity|lia]
 | |- _ =>cancel_left_associated
 end.
