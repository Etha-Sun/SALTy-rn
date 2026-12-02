From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From XtRvv Require Export NeonModel.
From VektoRvv Require Export RvvModel.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_rpart (I : list Z) (old : list (option Z))
  (w h is_ os r vl c : Z) : list (option Z) :=
  xt_mgen (Zlength old) (fun k =>
    let j := if w =? 1 then 0 else k/(os/4) in
    let i := if w =? 1 then k else k mod (os/4) in
    if (j <? w) && (i <? h) &&
      ((i <? r) || ((i <? r+vl) && (j <? c)))
    then Some (Znth (i*(is_/4)+j) I 0)
    else Znth k old None).

(* The immutable caller facts are bundled to keep QCP matching linear in the
   number of live locals. This is a definition, not an extra premise. *)
Definition xt_rdomain (n w h is_ os pi po : Z) (vf : Z -> Z)
  (input : list Z) (old : list (option Z)) : Prop :=
  1 <= w /\ 1 <= h /\ 0 <= is_ /\ is_ <= 18446744073709551615 /\
  0 <= os /\ os <= 18446744073709551615 /\ is_ mod 4 = 0 /\ os mod 4 = 0 /\
  xt_strideok w h os = 1 /\ xt_strideok h w is_ = 1 /\
  4 * xt_nin w h is_ <= 9223372036854775807 /\
  0 <= pi /\ 0 <= po /\ pi + 4 * xt_nin w h is_ <= 18446744073709551615 /\
  po + 4 * xt_nout w h os <= 18446744073709551615 /\
  Zlength input = xt_nin w h is_ /\ Zlength old = xt_nout w h os /\ vsl_ok n vf.

Definition xt_rstrides (is_ os si so : Z) : Prop :=
  si = is_ / 4 /\ so = os / 4.
Definition xt_rptr (pi po r si ip op : Z) : Prop :=
  ip = pi + 4 * r * si /\ op = po + 4 * r.
Definition xt_rcursor (ir oc c so ip op : Z) : Prop :=
  ip = ir + 4 * c /\ op = oc + 4 * c * so.
