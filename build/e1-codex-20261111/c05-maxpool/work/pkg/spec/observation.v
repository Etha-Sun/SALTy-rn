From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
Definition outputs_related (A B : list fp32) : Prop :=
  map bits_of_fp32 A = map bits_of_fp32 B.
Definition frame_preserved (old final : Z -> option fp32) (written : Z -> Prop) : Prop :=
  forall p, ~ written p -> final p = old p.
(* The lists range over all actually written outputs. No NaN/zero relaxation.
   The full C caller specification awaits the address-domain ruling.
   v1.5 has resolved both prefix and arbitrary mixed output-state frames. *)
