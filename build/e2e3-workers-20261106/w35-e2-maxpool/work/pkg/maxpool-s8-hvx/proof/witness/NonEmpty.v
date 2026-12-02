(* Non-emptiness of `equivalent` (gate s8): a concrete call (1 pixel, 1 channel, 1 kernel element) satisfies every pure conjunct of the Require of spec.c and the
   heap extents of the four arrays and the params struct are pairwise disjoint.  The statement `witness_statement` is generated from spec.c by check.py
   (Witness/Stmt.v); only this proof is hand-written.  The source buffer has 130 bytes: the HVX kernel needs channels + 127 readable bytes. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2.
From Witness Require Import Stmt.
Import ListNotations.
Local Open Scope Z_scope.

Theorem witness : witness_statement.
Proof.
  unfold witness_statement. try unfold mp_ctxu. unfold mp_ctx, mp_two62, mp_rows_ok, mp_kn, mp_addr.
  exists [100], [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0], [0], [0], 100, 0, 0, 0, 1, 1, 1, 1, 1000, 0, 0, 2000, 3000, 0, 1, 4000.
  repeat split.
  all: try (rewrite ?Zlength_cons, ?Zlength_nil; simpl; lia).
  all: first
    [ (repeat (apply Forall_cons; [simpl; lia | ]); apply Forall_nil)
    | (assert (p0 : p = 0) by lia; assert (e0 : e = 0) by lia; subst; rewrite ?Zlength_cons, ?Zlength_nil; unfold Znth; simpl; lia) ].
Qed.

Print Assumptions witness.
