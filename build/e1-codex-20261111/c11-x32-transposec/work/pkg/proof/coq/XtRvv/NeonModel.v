(* Public observation and memory bookkeeping, not intrinsic contracts.
   Option-valued output memory permits both initialized and undefined outputs.
   Every unmodified cell retains its own pre-call option. *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export Mem SeparationLogic.
From NeonLib Require Export NeonLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_nin (w h is_ : Z) := (h-1)*(is_/4) + 2*((w+1)/2).
Definition xt_nout (w h os : Z) := (w-1)*(os/4)+h.
Definition xt_rd (n q : Z) := n - n mod q.
Definition xt_doz (a b : Z) := if b <? a then a-b else 0.
Definition xt_ispo2 (n : Z) :=
  if n =? 0 then 0 else if Z.land n (n-1) =? 0 then 1 else 0.
Definition xt_strideok (w h s : Z) :=
  if (w =? 1) || (4*h <=? s) then 1 else 0.
Definition xt_ok (k w os : Z) := if k <? w then k*os else 0.
Definition xt_mgen (n : Z) (f : Z -> option Z) :=
  map (fun k => f (Z.of_nat k)) (seq 0 (Z.to_nat n)).
Definition xt_mpart (I : list Z) (old : list (option Z))
  (w h is_ os c r : Z) : list (option Z) :=
  xt_mgen (Zlength old) (fun k =>
    let j := if w =? 1 then 0 else k / (os/4) in
    let i := if w =? 1 then k else k mod (os/4) in
    if (j <? w) && (i <? h) &&
      ((j <? c) || ((j <? c+2) && (i <? r)))
    then Some (Znth (i*(is_/4)+j) I 0)
    else Znth k old None).
Definition xt_result (I : list Z) (old : list (option Z))
  (w h is_ os : Z) := xt_mpart I old w h is_ os w 0.
Definition xt_lane0 (v : list Z) := [Znth 0 v 0].
Definition xt_mput (old : list (option Z)) (offset : Z) (v : list Z) :=
  xt_mgen (Zlength old) (fun k =>
    if (offset <=? k) && (k <? offset + Zlength v)
    then Some (Znth (k-offset) v 0) else Znth k old None).
Local Open Scope sac.
Definition UndefStructPreduint32x2_t (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "uint32x2_t" ->ₛ "s") 2.
Definition UndefStructPreduint32x2x2_t (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "uint32x2x2_t" ->ₛ "s") 4.

Lemma xt_strideok_cases : forall w h s, xt_strideok w h s = 1 ->
  w=1 \/ 4*h<=s.
Proof.
  intros w h s E. unfold xt_strideok in E.
  destruct (Z.eqb_spec w 1); [auto|].
  destruct (Z.leb_spec (4*h) s); [auto|discriminate].
Qed.
Lemma xt_strideok_intro : forall w h s, w=1 \/ 4*h<=s ->
  xt_strideok w h s = 1.
Proof.
  intros w h s [E|E]; unfold xt_strideok.
  - subst; rewrite Z.eqb_refl; reflexivity.
  - assert (H : (4*h <=? s) = true) by (apply Z.leb_le; lia).
    rewrite H, Bool.orb_true_r; reflexivity.
Qed.
Lemma xt_mgen_length : forall n f, 0<=n -> Zlength (xt_mgen n f)=n.
Proof.
  intros. unfold xt_mgen. rewrite Zlength_correct, length_map, length_seq. lia.
Qed.
