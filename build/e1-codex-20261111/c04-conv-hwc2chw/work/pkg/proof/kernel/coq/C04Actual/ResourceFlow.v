(* Reuse W13's checked sep_apply variant without the inference pre-pass. *)
From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory DomainFacts StructsNeon.
From C04Join Require Import OutputMemory OutputBridge OutputWindowsAll.
From C04Lane Require Import OutputLane.
From C04Actual Require Import ResourceFacts AddressFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C04Actual Require Export ResourceTactics.
Ltac resource_flow :=
 repeat first [progress (
  match goal with |- ?pre |-- ?post =>
   match post with context[UIntArray.undef_full ?p ?n] =>
    match pre with context[UIntArray.full p n ?values] =>
      fsep_apply (UIntArray.full_to_undef_full p n values)
    end end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match pre with context[loan_frame ?f ?p ?n] =>
    tryif (match post with context[loan_frame f p n] => idtac end) then fail 1 else
     match pre with
     | context[FloatArray.mixed_full p n (some_all (snapshot f p n))] => fsep_apply (return_mixed f p n)
     | context[FloatArray.full p n (snapshot f p n)] => fsep_apply (return_array f p n)
     end
    end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match post with
   | context[FloatArray.mixed_full ?p ?n (some_all (snapshot ?f ?p ?n))] =>
    match pre with context[ro_data f] =>
     let Hr:=fresh in assert (Hr:readable f p n) by readable_from_domain f p n;
     fsep_apply (lend_mixed f p n Hr)
    end
   | context[FloatArray.full ?p ?n (snapshot ?f ?p ?n)] =>
    match pre with context[ro_data f] =>
     let Hr:=fresh in assert (Hr:readable f p n) by readable_from_domain f p n;
     fsep_apply (lend_array f p n Hr)
    end
   end end)].
