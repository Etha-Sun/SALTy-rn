(* Wrapper of xt_colok_net for the cells of the unit: the eight loaded rows are given as T0..T7 (the contents of the cells v3_r). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col XtX86Col2.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.

Definition xt_Tsel (T0 T1 T2 T3 T4 T5 T6 T7 : list Z) (r : Z) : list Z :=
  if r =? 0 then T0 else if r =? 1 then T1 else if r =? 2 then T2 else if r =? 3 then T3
  else if r =? 4 then T4 else if r =? 5 then T5 else if r =? 6 then T6 else T7.

Lemma xt_colok_L : forall IN IS g irow n c T0 T1 T2 T3 T4 T5 T6 T7,
  xt_bytes IN = 1 -> 0 <= n <= 8 -> 0 <= c < 8 ->
  (forall r, 0 <= r < n -> forall k, 0 <= k < 16 -> xb (xt_Tsel T0 T1 T2 T3 T4 T5 T6 T7 r) k = Znth ((irow + r) * IS + 16 * g + k) IN 0) ->
  xt_colok IN IS (8 * g + c) irow n (xn0 (xt_Tsel T0 T1 T2 T3 T4 T5 T6 T7) c) = 1.
Proof. intros. apply xt_colok_net; assumption. Qed.

(* the row r of the tile, loaded at offset 16 g + (irow + r) IS from the window IN *)
Lemma xt_load_row : forall IN IS g irow r off k, xt_bytes IN = 1 -> 0 <= k < 16 -> off = (irow + r) * IS + 16 * g ->
  xb (x86_mm_loadu_si128_b IN off) k = Znth ((irow + r) * IS + 16 * g + k) IN 0.
Proof. intros. subst off. apply loadb_xb; assumption. Qed.
