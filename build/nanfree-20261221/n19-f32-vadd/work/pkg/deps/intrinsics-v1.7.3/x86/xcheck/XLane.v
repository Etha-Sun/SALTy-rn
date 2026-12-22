(* XLane: lane-level lemmas and the lane-closing tactics of the cross-check files. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From X86Lib Require Import X86Base X86Range Xtac XFloat.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------------------------------------------------------------- sign conversions: conditional form <-> wrap form *)
Lemma s8_wrap : forall x, 0 <= x < 256 -> (if x <? 128 then x else x - 256) = (x + 128) mod 256 - 128.
Proof. intros. destruct (x <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; zlia. Qed.
Lemma s16_wrap : forall x, 0 <= x < 65536 -> (if x <? 32768 then x else x - 65536) = (x + 32768) mod 65536 - 32768.
Proof. intros. destruct (x <? 32768) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; zlia. Qed.
Lemma s32_wrap : forall x, 0 <= x < 4294967296 -> (if x <? 2147483648 then x else x - 4294967296) = (x + 2147483648) mod 4294967296 - 2147483648.
Proof. intros. destruct (x <? 2147483648) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; zlia. Qed.
Lemma s8_wrap' : forall x, 0 <= x < 256 -> (if x >=? 128 then x - 256 else x) = (x + 128) mod 256 - 128.
Proof. intros. rewrite Z.geb_leb. destruct (128 <=? x) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E]; zlia. Qed.

Ltac xrange := first [ assumption | rng | zlia ].

(* canonical forms: no conditionals for the sign conversions, /1 removed, double mod removed *)
Ltac xnorm :=
  repeat first
   [ rewrite Z.div_1_r
   | rewrite s8_wrap by xrange
   | rewrite s16_wrap by xrange
   | rewrite s32_wrap by xrange
   | rewrite s8_wrap' by xrange
   | rewrite Z.mod_mod by lia ].

(* case analysis on every boolean condition, then conversion of the hypotheses to propositions *)
Ltac xif1 :=
  match goal with
  | |- context [if ?c then _ else _] =>
      lazymatch c with true => fail | false => fail | _ => destruct c eqn:?; cbv iota end
  end.
Ltac xbool :=
  repeat match goal with
  | H : (?a <? ?b) = true |- _ => apply Z.ltb_lt in H
  | H : (?a <? ?b) = false |- _ => apply Z.ltb_ge in H
  | H : (?a <=? ?b) = true |- _ => apply Z.leb_le in H
  | H : (?a <=? ?b) = false |- _ => apply Z.leb_gt in H
  | H : (?a >=? ?b) = true |- _ => apply Z.geb_le in H
  | H : (?a >=? ?b) = false |- _ => apply Z.ltb_ge in H
  | H : (?a =? ?b) = true |- _ => apply Z.eqb_eq in H
  | H : (?a =? ?b) = false |- _ => apply Z.eqb_neq in H
  | H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  end.
Ltac xcases := repeat xif1; xbool.

(* closing one lane equation *)
Ltac xlane := first [ reflexivity | (xsimpl; reflexivity) | (xnorm; reflexivity) | (xnorm; zlia) | (xnorm; xcases; xsimpl; first [reflexivity | zlia]) ].
Ltac xclose :=
  xsimpl;
  repeat match goal with
  | |- _ :: _ = _ :: _ => apply cons_eq_intro; [ xlane | ]
  | |- nil = nil => reflexivity
  end;
  try reflexivity.

(* debugging only: show the first lane equation (never used in a checked proof) *)
