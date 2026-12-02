From Coq Require Import ZArith List Lia Reals Lra.
Import ListNotations.
Open Scope Z_scope.
(* Structural lemmas only: these do not establish the binary32 bridge. *)
Definition clip8 (lo hi x : Z) := Z.min (Z.max x lo) hi.
Lemma clipping_nonexpansive : forall lo hi x y,
 Z.abs (x-y) <= 1 -> Z.abs (clip8 lo hi x - clip8 lo hi y) <= 1.
Proof.
 intros lo hi x y H. apply Z.abs_le in H. apply Z.abs_le.
 unfold clip8.
 repeat match goal with
 | |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[? ->]|[? ->]]
 | |- context [Z.max ?a ?b] => destruct (Z.max_spec a b) as [[? ->]|[? ->]]
 end; lia.
Qed.
Lemma nearest_targets_close : forall (x y : R) (a b zp : Z),
 (Rabs (IZR a - x) <= /2)%R ->
 (Rabs (IZR b - y) <= /2)%R ->
 (Rabs (y - (x + IZR zp)) < 1)%R ->
 Z.abs (a+zp-b) <= 1.
Proof.
 intros x y a b zp Ha Hb Hxy.
 assert (Hr : (-2 < IZR (a+zp-b) < 2)%R).
 { rewrite minus_IZR, plus_IZR.
   unfold Rabs in *.
   repeat match goal with H : context [Rcase_abs ?t] |- _ => destruct (Rcase_abs t) end; lra. }
 destruct Hr as [Hl Hu].
 assert (-2 < a+zp-b) by (apply lt_IZR; exact Hl).
 assert (a+zp-b < 2) by (apply lt_IZR; exact Hu).
 apply Z.abs_le. lia.
Qed.
Lemma list_tolerance_lift : forall (f g : Z -> Z) xs,
 (forall x, In x xs -> Z.abs (f x-g x) <= 1) ->
 Forall2 (fun a b => Z.abs (a-b) <= 1) (map f xs) (map g xs).
Proof.
 intros f g xs. induction xs as [|x xs IH]; intros H; simpl.
 - constructor.
 - constructor; [apply H; left; reflexivity | apply IH; intros; apply H; right; assumption].
Qed.
Print Assumptions clipping_nonexpansive.
Print Assumptions nearest_targets_close.
Print Assumptions list_tolerance_lift.
