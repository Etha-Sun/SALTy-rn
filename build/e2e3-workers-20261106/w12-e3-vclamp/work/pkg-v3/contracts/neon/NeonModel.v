(* Shared NEON model for the byte-vector intrinsics used by the vclamp kernels (named Coq functions of the intrinsic contracts).
   Registers: int8x16_t/uint8x16_t = 16 scalar lanes; 64-bit registers = Z in [0, 2^64), lane k = byte k (little endian).
   Each function is tested against the real instruction (contracts/neon/difftest). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
From SimpleC.SL Require Import IntLib.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.
Import ListNotations.

Definition lane8s (w k : Z) : Z := signed_last_nbits (Z.shiftr w (8 * k)) 8.
Definition lane8u (w k : Z) : Z := unsigned_last_nbits (Z.shiftr w (8 * k)) 8.
Definition pack8 (m0 m1 m2 m3 m4 m5 m6 m7 : Z) : Z :=
  unsigned_last_nbits m0 8 + 256 * (unsigned_last_nbits m1 8 + 256 * (unsigned_last_nbits m2 8 +
  256 * (unsigned_last_nbits m3 8 + 256 * (unsigned_last_nbits m4 8 + 256 * (unsigned_last_nbits m5 8 +
  256 * (unsigned_last_nbits m6 8 + 256 * unsigned_last_nbits m7 8)))))).

Definition s8_min (a b : Z) : Z := Z.min a b.
Definition s8_max (a b : Z) : Z := Z.max a b.
Definition u8_min (a b : Z) : Z := Z.min a b.
Definition u8_max (a b : Z) : Z := Z.max a b.

Definition vlist16 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Z) : list Z :=
  [a0; a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; a15].
Definition vlist8 (a0 a1 a2 a3 a4 a5 a6 a7 : Z) : list Z := [a0; a1; a2; a3; a4; a5; a6; a7].
Definition vlist4 (a0 a1 a2 a3 : Z) : list Z := [a0; a1; a2; a3].
Definition vlist2 (a0 a1 : Z) : list Z := [a0; a1].
Definition vlist1 (a0 : Z) : list Z := [a0].

(* vext_s8 / vext_u8: byte k of the result is byte (k+n) of the 16-byte concatenation a:b *)
Definition ext_byte (a b n k : Z) : Z := if (k + n <? 8) then lane8u a (k + n) else lane8u b (k + n - 8).
Definition ext8 (a b n : Z) : Z :=
  pack8 (ext_byte a b n 0) (ext_byte a b n 1) (ext_byte a b n 2) (ext_byte a b n 3)
        (ext_byte a b n 4) (ext_byte a b n 5) (ext_byte a b n 6) (ext_byte a b n 7).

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

Definition UndefStructPreduint8x16_t (p:Z) : Assertion :=
 (&(p # "uint8x16_t" ->ₛ "s0")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s1")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s2")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s3")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s4")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s5")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s6")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s7")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s8")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s9")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s10")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s11")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s12")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s13")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s14")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s15")) # UChar |->_.
