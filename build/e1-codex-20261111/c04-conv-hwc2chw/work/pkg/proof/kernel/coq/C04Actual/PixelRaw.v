(* Unclamped public A pixels, with the right-bound test discharged for a full tile. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
Import ListNotations.
Local Open Scope Z_scope.
Definition raw_A F input zero weights h n top y x block ln :=
 fold_left (step_A F input zero weights h n top y x block ln) order_A
 (bits32 (get F (weights+4*(112*block+ln)))).
Definition full_step_A F input zero weights h n top y x block ln acc (t:Tap) :=
 let '(dx,ci,ky):=t in
 nl_fma acc (weight_bits F weights block ln dx ci ky) (image_bits F input zero h n top y x dx ci ky).
Lemma fold_left_ext_member : forall (A B:Type) (f g:A->B->A) l a,
 (forall x, In x l -> forall acc, f acc x=g acc x) -> fold_left f l a=fold_left g l a.
Proof.
 intros A B f g l; induction l as [|x l IH]; intros a H; [reflexivity|].
 cbn [fold_left]; rewrite (H x (or_introl eq_refl) a).
 apply IH; intros y Hy acc; apply H;right;assumption.
Qed.
Lemma fullwindow_raw : forall F input zero weights h n top y x block ln,
 2*x+1<n ->
 raw_A F input zero weights h n top y x block ln=
 fold_left (full_step_A F input zero weights h n top y x block ln) order_A
 (bits32 (get F (weights+4*(112*block+ln)))).
Proof.
 intros F input zero weights h n top y x block ln Hn; unfold raw_A.
 apply fold_left_ext_member; intros t Ht acc.
 unfold order_A in Ht; cbn [flat_map map seq] in Ht.
 repeat destruct Ht as [Ht|Ht]; try contradiction; subst t;
 unfold step_A,full_step_A;
 match goal with |- context[Z.leb n ?col] =>
 let E:=fresh in assert (E:Z.leb n col=false) by (apply Z.leb_gt;lia);
 rewrite E; reflexivity
 end.
Qed.
Print Assumptions fullwindow_raw.
