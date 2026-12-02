(* MpModel2: the context (numeric side conditions) shared by the kernel contracts and the equivalence spec. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition mp_two62 : Z := 4611686018427387904.

(* T: pointer table, F: source bytes at address fb, Out: output array, all as lists of Z.
   P pixels, K kernel elements, C channels; ioff/istride input offset and pixel stride (bytes);
   step: table entries per pixel; oinc: output pixel stride (bytes); w: extra readable slack after every row window. *)
Definition mp_ctx (T F Out : list Z) (fb K ioff istride step oinc C P w : Z) : Prop :=
  0 < P /\ P <= mp_two62 /\ 0 < C /\ C <= mp_two62 /\ 0 <= K /\ K <= mp_two62 /\
  0 <= step /\ step <= mp_two62 /\ 0 <= oinc /\ oinc <= mp_two62 /\
  0 <= ioff /\ ioff <= mp_two62 /\ 0 <= istride /\ istride <= mp_two62 /\
  ioff + (P - 1) * istride < mp_two62 /\
  Forall (fun x => 0 <= x < mp_two62) T /\
  0 <= fb /\ fb + Zlength F < mp_two62 /\
  (P - 1) * step + mp_kn K <= Zlength T /\
  (P - 1) * oinc + C <= Zlength Out /\
  0 <= w /\
  mp_rows_ok T F fb K ioff istride step C w P.

(* opaque product: hides the multiplication of two variables from QCP's arithmetic solver *)
Definition mp_mul (a b : Z) : Z := a * b.

(* u8 kernels: the numeric context plus: the source bytes are bytes (representation of the UCharArray content as a list of Z) *)
Definition mp_ctxu (T F Out : list Z) (fb K ioff istride step oinc C P w : Z) : Prop :=
  mp_ctx T F Out fb K ioff istride step oinc C P w /\ Forall (fun x => 0 <= x < 256) F.
