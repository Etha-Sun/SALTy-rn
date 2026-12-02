From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
Import ListNotations.
Local Open Scope Z_scope.

(* The two permitted operand orders of the shared NEON FADD contract. *)
Definition neon_lane (swap : bool) (u : Z) : Z :=
  let mag := nl_fabs u in
  let mask := if isnan 1258291200 || isnan u then 0
              else if nl_fabs 1258291200 <? mag then 4294967295 else 0 in
  let added := if swap then nl_fadd 1258291200 mag else nl_fadd mag 1258291200 in
  nl_bsl32 (Z.lor mask 2147483648) u (nl_fsub added 1258291200).

Definition neon_values (n : Z) (X Y : list fp32) : Prop :=
  Zlength Y = n /\ forall j, 0 <= j < n ->
    exists swap, Znth j Y (of32 0) = of32 (neon_lane swap (bits32 (Znth j X (of32 0)))).

Lemma neon_values_nil : forall X, neon_values 0 X [].
Proof. intros X. split; [reflexivity|]. intros j Hj. lia. Qed.
