(* Xtac: tactics and lemmas shared by the cross-check files (each package function vs the library function).
   Lists of known literal length are destructured into explicit lanes so that both sides can be computed symbolically. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition lanes_ok (X : list Z) : Prop := Forall (fun a => 0 <= a < 4294967296) X.
Definition lanes64_ok (X : list Z) : Prop := Forall (fun a => 0 <= a < 18446744073709551616) X.
(* element ranges of the QCP array predicates (they follow from store_*_range) *)
Definition bs_ok (X : list Z) : Prop := Forall (fun a => -128 <= a < 128) X.
Definition bu_ok (X : list Z) : Prop := Forall (fun a => 0 <= a < 256) X.
Definition i32_ok (X : list Z) : Prop := Forall (fun a => -2147483648 <= a < 2147483648) X.

Lemma Zlength_cons_split : forall (l : list Z) (n : Z), Zlength l = n -> 0 < n -> exists a l', l = a :: l' /\ Zlength l' = n - 1.
Proof.
  intros l n H Hn. destruct l as [|a l'].
  - rewrite Zlength_nil in H. lia.
  - exists a, l'. split; [reflexivity|]. rewrite Zlength_cons in H. lia.
Qed.
Lemma Zlength_nil_inv' : forall (l : list Z), Zlength l = 0 -> l = [].
Proof.
  intros l H. destruct l as [|a l']; [reflexivity|].
  rewrite Zlength_cons in H. pose proof (Zlength_nonneg l'). lia.
Qed.

(* peel a list of literal length n into n explicit elements *)
Ltac xpeel X H :=
  lazymatch type of H with
  | Zlength X = 0 => apply Zlength_nil_inv' in H; subst X
  | Zlength X = ?n =>
      let a := fresh "a" in let l' := fresh "l" in let E := fresh "E" in let H' := fresh "H" in
      destruct (Zlength_cons_split X _ H ltac:(lia)) as (a & l' & E & H');
      subst X; clear H;
      let n' := eval cbv in (n - 1) in
      change (n - 1) with n' in H';
      xpeel l' H'
  end.

Ltac xdestr :=
  repeat match goal with
  | H : Zlength ?X = ?n |- _ =>
      lazymatch n with
      | Zpos _ => xpeel X H
      | Z0 => xpeel X H
      end
  end;
  unfold lanes_ok, lanes64_ok, bs_ok, bu_ok, i32_ok in *;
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

Lemma mod_range_id : forall a, 0 <= a < 4294967296 -> a mod 4294967296 = a.
Proof. intros. apply Z.mod_small; lia. Qed.

Lemma cons_eq_intro : forall {A : Type} (a b : A) l m, a = b -> l = m -> a :: l = b :: m.
Proof. intros. subst. reflexivity. Qed.

Ltac xsimpl :=
  repeat match goal with
  | |- context [bits_of_fp32 (fp32_of_bits ?z)] => rewrite (bof z) by rng
  | |- context [fp32_of_bits (bits_of_fp32 ?x)] => rewrite (fob x)
  | |- context [?a mod 4294967296] => rewrite (mod_range_id a) by rng
  end.

(* the data operations must stay folded when simpl evaluates the index arithmetic *)
Arguments Z.testbit : simpl never.
Arguments Z.shiftl : simpl never.
Arguments Z.shiftr : simpl never.
Arguments Z.pow : simpl never.
Arguments Z.land : simpl never.
Arguments Z.lor : simpl never.
Arguments Z.lxor : simpl never.
Arguments Z.lnot : simpl never.
(* arithmetic: evaluate only when both arguments are numerals (index arithmetic), never unfold on a lane variable *)
Arguments Z.add : simpl nomatch.
Arguments Z.sub : simpl nomatch.
Arguments Z.mul : simpl nomatch.
Arguments Z.opp : simpl nomatch.
Arguments Z.div : simpl nomatch.
Arguments Z.modulo : simpl nomatch.
Arguments Z.max : simpl nomatch.
Arguments Z.min : simpl nomatch.

(* closed powers  a ^ b  -> numeral *)
Ltac xpow :=
  repeat match goal with
  | |- context [Z.pow ?a ?b] =>
      let v := eval vm_compute in (Z.pow a b) in
      lazymatch v with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end;
      change (Z.pow a b) with v
  end.

(* evaluation of both sides to explicit lists of lane expressions *)
Ltac xcomp := simpl; cbv [Znth]; simpl; xpow.

(* linear integer arithmetic including div / mod by numerals (plain lia treats them as atoms) *)
Ltac zlia := Z.to_euclidean_division_equations; lia.
