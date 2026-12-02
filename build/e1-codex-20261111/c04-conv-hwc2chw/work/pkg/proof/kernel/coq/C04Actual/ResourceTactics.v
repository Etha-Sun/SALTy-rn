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
Ltac fsep_apply H :=
  (let h := fresh "Hlemma" in pose proof H as h;
   set_String_name;
   let rec find_lemmapre_rec h :=
    (lazymatch type of h with
     | forall x:?T, _ => lazymatch type of T with
                         | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                         | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                         end
     | ?T -> _ => lazymatch type of T with
                  | Prop => let H' := fresh "H" in cut (T);[ intro H'; specialize (h H'); find_lemmapre_rec h | ]
                  | _ => let _x := fresh "_x" in evar (_x : T); specialize(h _x); subst _x; find_lemmapre_rec h
                  end
     | ?P |-- ?Q => match type of h with
                    | ?P |-- _ => let L := (sepconlistasrts P) in sep_apply_L L h; clear h
                    end
     | ?P --||-- ?Q => find_lemmapre_rec (P |-- Q)
     end) in find_lemmapre_rec h) ; sepcon_assoc_change ; subst_all_strings.

Ltac readable_from_domain f base count :=
 first [change (readable f base 1); apply present_readable_one; assumption
 | apply window_readable; eapply domain_row_window; eassumption
 | apply window_readable;
   match goal with HD:input_domain _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    let Hcopy:=fresh in pose proof HD as Hcopy; unfold input_domain in Hcopy; tauto
   end].
Ltac resource_steps :=
 repeat first [progress (
  match goal with |- ?pre |-- ?post =>
   match post with context[UIntArray.undef_full ?p ?n] =>
    match pre with context[UIntArray.full p n ?values] =>
      fsep_apply (UIntArray.full_to_undef_full p n values)
    end end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match post with context[ro_data ?f] =>
    match pre with context[loan_frame f ?p ?n] =>
     match pre with
     | context[FloatArray.mixed_full p n (some_all (snapshot f p n))] => fsep_apply (return_mixed f p n)
     | context[FloatArray.full p n (snapshot f p n)] => fsep_apply (return_array f p n)
     end
    end end end)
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
