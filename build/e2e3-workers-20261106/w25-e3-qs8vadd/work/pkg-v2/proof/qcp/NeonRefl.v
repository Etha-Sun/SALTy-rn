(* Reflective cancellation of separating-conjunction chains: QCP's own normalisation tactics rewrite the whole assertion once per
   atom and do not scale to the ~170-atom states of the whole-kernel NEON unit.  Both sides are reified into trees of indices into a
   table of the left-hand atoms; the goal is closed when the two index multisets agree (checked by vm_compute). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Sorting.Permutation Coq.Arith.PeanoNat Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.

Inductive Tr : Type := Lf (i : nat) | Nd (a b : Tr).

Fixpoint interp (tab : list Assertion) (t : Tr) : Assertion :=
  match t with Lf i => nth i tab emp | Nd a b => interp tab a ** interp tab b end.

Fixpoint flat (t : Tr) : list nat :=
  match t with Lf i => i :: nil | Nd a b => flat a ++ flat b end.

Fixpoint sc (tab : list Assertion) (l : list nat) : Assertion :=
  match l with nil => emp | i :: r => nth i tab emp ** sc tab r end.

Lemma asc2 : forall x y z : Assertion, (x ** y) ** z |-- x ** (y ** z).
Proof. intros. rewrite (logic_equiv_sepcon_assoc x y z). apply derivable1_refl. Qed.

Lemma sc_app : forall tab l1 l2, sc tab l1 ** sc tab l2 |-- sc tab (l1 ++ l2).
Proof.
  intros tab l1. induction l1 as [|i r IH]; intros l2; simpl.
  - rewrite (logic_equiv_sepcon_comm emp). rewrite logic_equiv_sepcon_emp. apply derivable1_refl.
  - eapply derivable1_trans; [apply asc2 |].
    apply derivable1_sepcon_mono; [apply derivable1_refl | apply IH].
Qed.

Lemma interp_sc : forall tab t, interp tab t |-- sc tab (flat t).
Proof.
  intros tab t. induction t as [i | a IHa b IHb]; simpl.
  - rewrite <- logic_equiv_sepcon_emp at 1. apply derivable1_refl.
  - eapply derivable1_trans; [apply derivable1_sepcon_mono; [apply IHa | apply IHb] |]. apply sc_app.
Qed.

Lemma sc_app' : forall tab l1 l2, sc tab (l1 ++ l2) |-- sc tab l1 ** sc tab l2.
Proof.
  intros tab l1. induction l1 as [|i r IH]; intros l2; simpl.
  - rewrite (logic_equiv_sepcon_comm emp). rewrite logic_equiv_sepcon_emp. apply derivable1_refl.
  - eapply derivable1_trans; [apply derivable1_sepcon_mono; [apply derivable1_refl | apply IH] |].
    apply derivable1_sepcon_assoc1.
Qed.

Lemma sc_interp : forall tab t, sc tab (flat t) |-- interp tab t.
Proof.
  intros tab t. induction t as [i | a IHa b IHb]; simpl.
  - rewrite logic_equiv_sepcon_emp. apply derivable1_refl.
  - eapply derivable1_trans; [apply sc_app' |]. apply derivable1_sepcon_mono; auto.
Qed.

Lemma sc_perm : forall tab l1 l2, Permutation l1 l2 -> sc tab l1 |-- sc tab l2.
Proof.
  intros tab l1 l2 H. induction H; simpl.
  - apply derivable1_refl.
  - apply derivable1_sepcon_mono; [apply derivable1_refl | auto].
  - eapply derivable1_trans; [apply derivable1_sepcon_assoc1 |].
    eapply derivable1_trans; [apply derivable1_sepcon_mono; [apply derivable1_sepcon_comm | apply derivable1_refl] |].
    apply asc2.
  - eapply derivable1_trans; eauto.
Qed.

Definition perm_chk (l1 l2 : list nat) : bool :=
  forallb (fun i => Nat.eqb (count_occ Nat.eq_dec l1 i) (count_occ Nat.eq_dec l2 i)) (l1 ++ l2).

Lemma perm_chk_sound : forall l1 l2, perm_chk l1 l2 = true -> Permutation l1 l2.
Proof.
  intros l1 l2 H. unfold perm_chk in H. rewrite forallb_forall in H.
  apply (proj2 (Permutation_count_occ Nat.eq_dec l1 l2)). intros x.
  destruct (in_dec Nat.eq_dec x (l1 ++ l2)) as [Hin | Hnin].
  - apply Nat.eqb_eq. apply H. exact Hin.
  - rewrite in_app_iff in Hnin. apply Classical_Prop.not_or_and in Hnin as [N1 N2].
    rewrite (proj1 (count_occ_not_In Nat.eq_dec l1 x) N1), (proj1 (count_occ_not_In Nat.eq_dec l2 x) N2). reflexivity.
Qed.

Lemma refl_cancel : forall tab tl tr, perm_chk (flat tl) (flat tr) = true -> interp tab tl |-- interp tab tr.
Proof.
  intros tab tl tr H. eapply derivable1_trans; [apply interp_sc |].
  eapply derivable1_trans; [apply sc_perm, perm_chk_sound, H |]. apply sc_interp.
Qed.

Ltac leaves t acc :=
  lazymatch t with
  | ?a ** ?b => let acc1 := leaves b acc in leaves a acc1
  | ?x => constr:(cons x acc)
  end.

Ltac idx x tab n :=
  lazymatch tab with
  | cons ?h ?r => constr:(ltac:(first [ constr_eq h x; exact n | let v := idx x r constr:(S n) in exact v ]) : nat)
  | nil => fail "atom not in table" x
  end.

Ltac tree t tab :=
  lazymatch t with
  | ?a ** ?b => let ta := tree a tab in let tb := tree b tab in constr:(Nd ta tb)
  | ?x => let i := idx x tab O in constr:(Lf i)
  end.

Ltac rcancel :=
  lazymatch goal with
  | |- ?L |-- ?R =>
    let tab := leaves L (@nil Assertion) in
    let tl := tree L tab in
    let tr := tree R tab in
    apply (refl_cancel tab tl tr);
    vm_compute; reflexivity
  end.

Lemma dump_pure : forall (P : Assertion) (Q : Prop), Q -> P |-- “ Q ”.
Proof. intros. apply dump_spatial_left. exact H. Qed.

