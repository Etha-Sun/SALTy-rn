(* Xtac: tactics and lemmas shared by the cross-check files (each package function vs the library function).
   Lists of 4 / 8 lanes are destructured into explicit lanes so that both sides can be computed symbolically. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition lanes_ok (X : list Z) : Prop := Forall (fun a => 0 <= a < 4294967296) X.

Definition lanes64_ok (X : list Z) : Prop := Forall (fun a => 0 <= a < 18446744073709551616) X.
Lemma len2 : forall (l : list Z), Zlength l = 2 -> exists a0 a1, l = [a0; a1].
Proof.
  intros l H. destruct l as [|a0 [|a1 [|a2 l]]]; try (rewrite Zlength_correct in H; simpl in H; lia).
  eauto.
Qed.
Lemma len4 : forall (l : list Z), Zlength l = 4 -> exists a0 a1 a2 a3, l = [a0; a1; a2; a3].
Proof.
  intros l H. destruct l as [|a0 [|a1 [|a2 [|a3 [|a4 l]]]]]; try (rewrite Zlength_correct in H; simpl in H; lia).
  eauto.
Qed.
Lemma len8 : forall (l : list Z), Zlength l = 8 -> exists a0 a1 a2 a3 a4 a5 a6 a7, l = [a0; a1; a2; a3; a4; a5; a6; a7].
Proof.
  intros l H. destruct l as [|a0 [|a1 [|a2 [|a3 [|a4 [|a5 [|a6 [|a7 [|a8 l]]]]]]]]]; try (rewrite Zlength_correct in H; simpl in H; lia).
  eauto 20.
Qed.

(* destructure every list of known length 4 / 8 and expand the lane-range hypotheses *)
Ltac xdestr :=
  repeat match goal with
  | H : Zlength ?X = 8 |- _ =>
      let a0 := fresh "a" in let a1 := fresh "a" in let a2 := fresh "a" in let a3 := fresh "a" in
      let a4 := fresh "a" in let a5 := fresh "a" in let a6 := fresh "a" in let a7 := fresh "a" in
      destruct (len8 X H) as (a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & ->); clear H
  | H : Zlength ?X = 4 |- _ =>
      let a0 := fresh "a" in let a1 := fresh "a" in let a2 := fresh "a" in let a3 := fresh "a" in
      destruct (len4 X H) as (a0 & a1 & a2 & a3 & ->); clear H
  | H : Zlength ?X = 2 |- _ =>
      let a0 := fresh "a" in let a1 := fresh "a" in
      destruct (len2 X H) as (a0 & a1 & ->); clear H
  end;
  unfold lanes_ok, lanes64_ok in *;
  repeat match goal with
  | H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H
  | H : Forall _ nil |- _ => clear H
  end.

From SimpleC.SL Require Import FloatLib.
Require X86Lib.X86Base X86Lib.X86Range.
Lemma bof : forall z, 0 <= z < 4294967296 -> bits_of_fp32 (fp32_of_bits z) = z.
Proof. intros z H. exact (X86Lib.X86Base.bits32_of32 z H). Qed.
Lemma fob : forall x, fp32_of_bits (bits_of_fp32 x) = x.
Proof. exact X86Lib.X86Base.of32_bits32. Qed.

(* range of the bit-pattern expressions that occur in lanes *)
Ltac rng :=
  first [ assumption | lia
        | (apply X86Lib.X86Range.lor_range; rng)
        | (apply X86Lib.X86Range.land_range; rng)
        | (apply X86Lib.X86Range.lxor_range; rng)
        | (apply X86Lib.X86Range.andnot_range; rng) ].

Ltac xsimpl :=
  repeat match goal with
  | |- context [bits_of_fp32 (fp32_of_bits ?z)] => rewrite (bof z) by rng
  | |- context [fp32_of_bits (bits_of_fp32 ?x)] => rewrite (fob x)
  end.

(* closing the goal once both sides are explicit lists of lane expressions *)
Ltac xfin :=
  simpl; xsimpl;
  repeat first [reflexivity | f_equal | (match goal with |- context [if ?c then _ else _] => destruct c end)].

Lemma agen8_base : forall {A : Type} (g : Z -> A), X86Lib.X86Base.agen 8 g = [g 0; g 1; g 2; g 3; g 4; g 5; g 6; g 7].
Proof. intros. reflexivity. Qed.
Lemma agen4_base : forall {A : Type} (g : Z -> A), X86Lib.X86Base.agen 4 g = [g 0; g 1; g 2; g 3].
Proof. intros. reflexivity. Qed.
Lemma agen2_base : forall {A : Type} (g : Z -> A), X86Lib.X86Base.agen 2 g = [g 0; g 1].
Proof. intros. reflexivity. Qed.

Lemma mod_range_id : forall a, 0 <= a < 4294967296 -> a mod 4294967296 = a.
Proof. intros. apply Z.mod_small; lia. Qed.
