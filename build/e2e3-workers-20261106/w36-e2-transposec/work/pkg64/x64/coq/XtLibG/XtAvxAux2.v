(* Small facts used by the aux (partial_solve) obligations of the AVX unit. *)
From Coq Require Import ZArith List Lia.
From XtLib Require Import XtDefs.
Local Open Scope Z_scope.

(* rem = min (BW - 4 g - 1) 3 : the mask-table index range and the column bound *)
Lemma xt_min_rem : forall r a, r = xt_min a 3 -> 0 <= a -> 0 <= r /\ r <= 3 /\ r <= a.
Proof. intros r a H Ha. subst r. unfold xt_min. destruct (3 <? a) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.

(* marker used by the aux tactics to visit each hypothesis once *)
Definition xt_tag (P : Prop) : Prop := P.

From XtLib Require Import XtX86.
Lemma xt_al0 : forall w os, xt_al 0 w os = 0.
Proof. intros. unfold xt_al. destruct (Z.ltb 0 w); lia. Qed.

Lemma xt_lxor3 : forall r, 0 <= r <= 3 -> 0 <= Z.lxor r 3 /\ Z.lxor r 3 <= 3.
Proof. intros r H. assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) as [-> | [-> | [-> | ->]]] by lia; vm_compute; split; discriminate. Qed.
