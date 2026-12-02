(* Functional model shared by both f32-ibilinear kernels (SSE u8 and RVV u4v).
   Everything here is a definition or a lemma about definitions; nothing is assumed. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Naming aliases of QCP's FloatArray, so that the read-only source window, the output array and the
   weights array are three distinct spatial predicates (QCP cannot instantiate a With-bound base pointer
   when two FloatArray::full predicates are in scope). They are definitionally FloatArray. *)
Module InFloatArray.
  Definition full (p n : Z) (l : list fp32) : Assertion := FloatArray.full p n l.
End InFloatArray.
Module OutFloatArray.
  Definition full (p n : Z) (l : list fp32) : Assertion := FloatArray.full p n l.
End OutFloatArray.

Definition fz : fp32 := fp32_zero.
(* Leibniz equality of floats; QCP's annotation `==` on fp32 is fp32_eq (numeric, false on NaN). *)
Definition fp32_is (x y : fp32) : Prop := x = y.
Definition two64 : Z := 18446744073709551616.
Definition two62 : Z := 4611686018427387904.
Definition wrap64 (z : Z) : Z := unsigned_last_nbits z 64.

(* ---- the reference computation of one output element ---- *)
Definition ib_elem (tl tr bl br ah av : fp32) : fp32 :=
  let t := fp32_add tl (fp32_mul (fp32_sub tr tl) ah) in
  let b := fp32_add bl (fp32_mul (fp32_sub br bl) ah) in
  fp32_add t (fp32_mul (fp32_sub b t) av).

(* ---- indexed lists ---- *)
Fixpoint lanes_n {A : Type} (f : Z -> A) (i : Z) (cnt : nat) : list A :=
  match cnt with
  | O => nil
  | S c => f i :: lanes_n f (i + 1) c
  end.
Definition lanes {A : Type} (vl : Z) (f : Z -> A) : list A := lanes_n f 0 (Z.to_nat vl).

(* ---- addresses of the four rows of pixel q (T = pointer table, byte offset off) ---- *)
Definition ib_addr (T : list Z) (off q : Z) : Z :=
  unsigned_last_nbits (unsigned_last_nbits (Znth q T 0) 64 + off) 64.
Definition ib_row (T : list Z) (off fb q : Z) : Z := (ib_addr T off q - fb) / 4.

Definition ib_val (T : list Z) (F W : list fp32) (off fb k j : Z) : fp32 :=
  ib_elem (Znth (ib_row T off fb (4 * k) + j) F fz)
          (Znth (ib_row T off fb (4 * k + 1) + j) F fz)
          (Znth (ib_row T off fb (4 * k + 2) + j) F fz)
          (Znth (ib_row T off fb (4 * k + 3) + j) F fz)
          (Znth (2 * k) W fz) (Znth (2 * k + 1) W fz).

Definition ib_pix (T : list Z) (F W : list fp32) (off fb k lo cnt : Z) : list fp32 :=
  lanes cnt (fun j => ib_val T F W off fb k (lo + j)).

Definition ib_write (L : list fp32) (s : Z) (X : list fp32) : list fp32 :=
  sublist 0 s L ++ X ++ sublist (s + Zlength X) (Zlength L) L.

Fixpoint ib_run_n (T : list Z) (F W : list fp32) (off fb n inc4 : Z) (Out : list fp32) (k : nat) : list fp32 :=
  match k with
  | O => Out
  | S k' => ib_write (ib_run_n T F W off fb n inc4 Out k') (Z.of_nat k' * (n + inc4))
                     (ib_pix T F W off fb (Z.of_nat k') 0 n)
  end.
Definition ib_run (T : list Z) (F W Out : list fp32) (off fb n inc4 k : Z) : list fp32 :=
  ib_run_n T F W off fb n inc4 Out (Z.to_nat k).
Definition ib_state (T : list Z) (F W Out : list fp32) (off fb n inc4 k d : Z) : list fp32 :=
  ib_write (ib_run T F W Out off fb n inc4 k) (k * (n + inc4)) (ib_pix T F W off fb k 0 d).

(* ---- input domain (reviewed with spec.c) ---- *)
Definition ib_rows_ok (T : list Z) (off fb n m P : Z) : Prop :=
  forall q, 0 <= q < 4 * P ->
    0 <= ib_addr T off q - fb /\ (ib_addr T off q - fb) mod 4 = 0 /\
    (ib_addr T off q - fb) / 4 + n + 3 <= m.
Definition ib_geom (n inc4 P tot : Z) : Prop :=
  0 < n /\ 0 <= inc4 /\ 0 < P /\ (P - 1) * (n + inc4) + n <= tot.
