From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac opaque_leaves_rec l :=
 lazymatch l with
 | nil => idtac
 | cons (norm_asrt ?v) ?tail =>
   try (let cell := fresh "cell" in let H := fresh "Ecell" in
        remember v as cell eqn:H; clear H);
   opaque_leaves_rec tail
 end.
Ltac opaque_leaves :=
 match goal with |- ?P |-- ?Q =>
 let leaves := All_listasrts P in opaque_leaves_rec leaves end.
Lemma rvv_pull_through : forall A P q R : Assertion,
 (P |-- q ** R) -> (A ** P |-- q ** (A ** R)).
Proof.
 intros A P q R H. eapply derivable1_trans.
 - apply derivable1_sepcon_mono; [apply derivable1_refl | exact H].
 - rewrite (logic_equiv_sepcon_swap A q R). apply derivable1_refl.
Qed.
Lemma rvv_pull_left : forall A P q R : Assertion,
 (P |-- q ** R) -> (P ** A |-- q ** (R ** A)).
Proof.
 intros A P q R H. eapply derivable1_trans.
 - apply derivable1_sepcon_mono;[exact H|apply derivable1_refl].
 - rewrite <- (logic_equiv_sepcon_assoc q R A). apply derivable1_refl.
Qed.
Ltac pull_cell q :=
 lazymatch goal with
 | |- q ** ?tail |-- _ => apply derivable1_refl
 | |- ?a ** q |-- _ => apply derivable1_sepcon_comm
 | |- ?a ** ?tail |-- _ =>
   first[eapply rvv_pull_left;pull_cell q|eapply rvv_pull_through;pull_cell q]
 end.
Ltac fast_cancel :=
 lazymatch goal with
 | |- ?P |-- ?P => apply derivable1_refl
 | |- ?P |-- ?q ** ?Q =>
   eapply (derivable1_trans P (q ** _) (q ** Q));
   [pull_cell q | apply derivable1_sepcon_mono; [apply derivable1_refl | fast_cancel]]
 end.

(* Keep scalar program cells visible until their equality aliases are rewritten;
   abstract the shared, potentially large vector and buffer predicates first. *)
Ltac opaque_arrays_rec l :=
 lazymatch l with
 | nil=>idtac
 | cons (norm_asrt ?v) ?tail =>
   lazymatch v with
   | UIntArray.full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | UCharArray.full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | FloatArray.full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | FloatArray.mixed_full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | UIntArray.mixed_full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | PtrArray.full _ _ _ => let X:=fresh "arr" in let H:=fresh "Earr" in remember v as X eqn:H;clear H
   | _=>idtac end;
   opaque_arrays_rec tail
 end.
Ltac opaque_arrays := match goal with |- ?P |-- ?Q => let l:=All_listasrts P in opaque_arrays_rec l end.

Lemma pure_right : forall (P:Prop)(A:Assertion),P->A |-- “ P ”.
Proof. intros P A H;unfold derivable1;intros;exact H. Qed.
Ltac cancel_left_associated :=
 lazymatch goal with
 | |- ?P |-- ?P=>apply derivable1_refl
 | |- ?P |-- ?Q ** ?q =>
   eapply(derivable1_trans P (q ** Q) (Q ** q));
   [eapply(derivable1_trans P (q ** _) (q ** Q));
    [pull_cell q|apply derivable1_sepcon_mono;[apply derivable1_refl|cancel_left_associated]]
   |apply derivable1_sepcon_comm]
 end.
Ltac close_pure_and_frame :=
 lazymatch goal with
 | |- _ |-- ?P && ?Q=>apply _derivable1_andp_intros;[close_pure_and_frame|close_pure_and_frame]
 | |- _ |-- “ ?P ”=>apply pure_right;assumption
 | |- _ =>cancel_left_associated
 end.
