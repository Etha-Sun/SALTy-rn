(* XFloat: floating-point facts used by the cross-check files (NaN-selector independence of the IEEE operations,
   bit-pattern classification of binary32 values).  Only the Coq standard library, Flocq, QCP's FloatLib and the unified
   library X86Base are used. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From X86Lib Require Import X86Base.
Import ListNotations.
Local Open Scope Z_scope.
