(* Model for the RmaxNeon units: undefined-struct predicates for the NEON vector types. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredint8x16_t (p:Z) : Assertion :=
 (&(p # "int8x16_t" ->ₛ "s0")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s1")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s2")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s3")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s4")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s5")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s6")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s7")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s8")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s9")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s10")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s11")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s12")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s13")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s14")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s15")) # Char |->_.

From RmaxSpec Require Import RmaxSpec.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.

(* Packed int8x8_t: a 64-bit register, lane k = byte k (little endian).
   pack8 is Horner in the unsigned bytes (m0 is the least significant byte). *)
Definition lane8 (w k : Z) : Z := signed_last_nbits (Z.shiftr w (8 * k)) 8.
Definition pack8 (m0 m1 m2 m3 m4 m5 m6 m7 : Z) : Z :=
  unsigned_last_nbits m0 8 + 256 * (unsigned_last_nbits m1 8 + 256 * (unsigned_last_nbits m2 8 +
  256 * (unsigned_last_nbits m3 8 + 256 * (unsigned_last_nbits m4 8 + 256 * (unsigned_last_nbits m5 8 +
  256 * (unsigned_last_nbits m6 8 + 256 * unsigned_last_nbits m7 8)))))).

(* r is the maximum of init and of A[i] over the index set S. *)
Definition MaxOf (init : Z) (A : list Z) (S : Z -> Prop) (r : Z) : Prop :=
  init <= r /\ (forall i, S i -> Znth i A 0 <= r) /\ (r = init \/ exists i, S i /\ Znth i A 0 = r).

(* Lane value r of a vector accumulating the strided class {i < pos | i mod m = c} (together with init). *)
Definition LaneMax (init : Z) (A : list Z) (pos m c : Z) (r : Z) : Prop :=
  MaxOf init A (fun i => 0 <= i < pos /\ i mod m = c) r.

(* 16 lanes: lane j holds the class (off + j) modulo m; pos is a multiple of m. *)
Definition lane_inv (init : Z) (A : list Z) (pos m off : Z) (V : list Z) : Prop :=
  Zlength V = 16 /\ 0 <= pos /\ pos mod m = 0 /\
  forall j, 0 <= j < 16 -> LaneMax init A pos m (off + j) (Znth j V 0).

(* every element of the first n positions of A is an int8 value (follows from CharArray::full) *)
Definition int8_list (A : list Z) (n : Z) : Prop :=
  forall i, 0 <= i < n -> -128 <= Znth i A 0 <= 127.
