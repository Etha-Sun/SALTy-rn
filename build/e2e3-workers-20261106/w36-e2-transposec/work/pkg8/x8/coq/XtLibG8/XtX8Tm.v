(* Tail of the x8 unit: unfolding lemmas of the register-state functions (used by the entailment tactics). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From X86Lib Require Import X86Base X86Lib.
From XtLibG8 Require Import XtX8Net XtX8Sh XtX8Tl.
Import ListNotations.
Local Open Scope Z_scope.

Lemma xt_rg0_unfold : forall IN gb irow IS bh U c, xt_rg0 IN gb irow IS bh U c = xt_nwT IN gb irow IS bh U c.
Proof. reflexivity. Qed.

Lemma xt_rg1_z : forall IN gb irow IS bh U b8 c, b8 = 0 -> xt_rg1 IN gb irow IS bh U b8 c = xt_rg0 IN gb irow IS bh U c.
Proof. intros. subst. reflexivity. Qed.
Lemma xt_rg1_nz : forall IN gb irow IS bh U b8 c, b8 <> 0 -> xt_rg1 IN gb irow IS bh U b8 c = x86_mm_unpackhi_epi64 (xt_rg0 IN gb irow IS bh U c) (xt_rg0 IN gb irow IS bh U c).
Proof. intros. unfold xt_rg1, xt_R1, xt_rg0. destruct (b8 =? 0) eqn:E; [ apply Z.eqb_eq in E; lia | reflexivity ]. Qed.

Lemma xt_rg2_z : forall IN gb irow IS bh U b8 b4 c, b4 = 0 -> xt_rg2 IN gb irow IS bh U b8 b4 c = xt_rg1 IN gb irow IS bh U b8 c.
Proof. intros. subst. reflexivity. Qed.
Lemma xt_rg2_nz : forall IN gb irow IS bh U b8 b4 c, b4 <> 0 -> xt_rg2 IN gb irow IS bh U b8 b4 c = x86_mm_srli_epi64 (xt_rg1 IN gb irow IS bh U b8 c) 32.
Proof. intros. unfold xt_rg2, xt_R2, xt_rg1. cbv zeta. destruct (b4 =? 0) eqn:E; [ apply Z.eqb_eq in E; lia | reflexivity ]. Qed.

Lemma xt_rg3_z : forall IN gb irow IS bh U b8 b4 b2 c, b2 = 0 -> xt_rg3 IN gb irow IS bh U b8 b4 b2 c = xt_rg2 IN gb irow IS bh U b8 b4 c.
Proof. intros. subst. reflexivity. Qed.
Lemma xt_rg3_nz : forall IN gb irow IS bh U b8 b4 b2 c, b2 <> 0 -> xt_rg3 IN gb irow IS bh U b8 b4 b2 c = x86_mm_srli_epi32 (xt_rg2 IN gb irow IS bh U b8 b4 c) 16.
Proof. intros. unfold xt_rg3, xt_R3, xt_rg2. cbv zeta. destruct (b2 =? 0) eqn:E; [ apply Z.eqb_eq in E; lia | reflexivity ]. Qed.
