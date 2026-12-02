(* MpX86: x86 side of the maxpool proofs: struct predicate of the local registers, the relation of a partially initialised 16-byte load,
   and the helper functions of the wrapper contracts (xnn_load_tail_safe / xnn_store_tail). *)
From Coq Require Import ZArith String List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition UndefStructPred__m128i (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m128i" ->ₛ "s") 4.

(* the register R (4 lanes) holds the first c bytes of T from index i (the other lanes' bytes are unconstrained) *)
Definition mp_tail_rel (T : list Z) (i c : Z) (R : list Z) : Prop :=
  Zlength R = 4 /\ (forall j, 0 <= j < 4 -> 0 <= Znth j R 0 < M32) /\
  forall k, 0 <= k < c -> bsel R k = Znth (i + k) T 0 mod 256.

(* the c bytes stored by xnn_store_tail: the first c bytes of the register, signed (sg = 1) or unsigned *)
Definition mp_tail_bytes (sg : Z) (V : list Z) (c : Z) : list Z :=
  if sg =? 1 then x86_store_bytes_s V c else x86_store_bytes_u V c.

(* a register value: 4 lanes, each a 32-bit pattern *)
Definition mp_reg_ok (V : list Z) : Prop := Zlength V = 4 /\ forall j, 0 <= j < 4 -> 0 <= Znth j V 0 < M32.

(* xnn_store_tail: after the stores that consumed s bytes, the first c - s bytes of the register W are the bytes s.. of the original V *)
Definition mp_tinv (W V : list Z) (c s : Z) : Prop :=
  mp_reg_ok W /\ forall k, 0 <= k < c - s -> bsel W k = bsel V (s + k).

Lemma x86_sz_char : sizeof_front_end_type FET_char = 1.
Proof. reflexivity. Qed.
Lemma x86_sz_uchar : sizeof_front_end_type FET_uchar = 1.
Proof. reflexivity. Qed.

(* the four bits of the tail length of xnn_store_tail *)
Lemma bits_cases : forall c, 0 <= c < 16 ->
  (Z.land c 8 = 0 \/ Z.land c 8 = 8) /\ (Z.land c 4 = 0 \/ Z.land c 4 = 4) /\
  (Z.land c 2 = 0 \/ Z.land c 2 = 2) /\ (Z.land c 1 = 0 \/ Z.land c 1 = 1) /\
  c = Z.land c 8 + Z.land c 4 + Z.land c 2 + Z.land c 1 /\
  (Z.land c 8 = 8 -> 8 <= c) /\ (Z.land c 4 = 4 -> 4 <= c mod 8) /\ (Z.land c 2 = 2 -> 2 <= c mod 4) /\ (Z.land c 1 = 1 -> 1 <= c mod 2).
Proof.
  intros c Hc. assert (c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15) by lia.
  destruct H as [H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]]]]]; subst c; vm_compute; intuition; discriminate.
Qed.
