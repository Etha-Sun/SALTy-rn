(* Reuse checked write loans for the actual store call boundaries. *)
From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory.
From C04Join Require Import OutputMemory OutputBridge OutputWindowsAll.
From C04Lane Require Import OutputLane.
From C04Actual Require Import ResourceFlow ArithmeticTactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma lend_window_two : forall W O p n,
 output_window W p n -> 2<=n ->
 out_data W O |-- FloatArray.undef_full p 2 ** out_loan_two W O p.
Proof.
 intros W O p n [Hnd Hw] Hn.
 apply output_lend_two_framed; [exact Hnd| |].
 - replace p with (p+4*0) by ring; apply Hw; lia.
 - replace (p+4) with (p+4*1) by ring; apply Hw; lia.
Qed.
Ltac output_steps :=
 repeat first [progress (
  match goal with |- ?pre |-- ?post =>
   match pre with context[out_loan_two ?w ?o ?p] =>
    match pre with context[FloatArray.full p 2 (n_vst1_f32 ?v)] =>
     fsep_apply (return_store_two w o p v)
    end end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match pre with context[out_loan_one ?w ?o ?p] =>
    match pre with context[FloatArray.full p 1 (n_vst1q_lane_f32 ?v ?imm)] =>
     fsep_apply (return_store_lane w o p v imm)
    end end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match post with context[out_loan_two ?w ?o ?p] =>
    match pre with context[out_data w o] =>
     match goal with Hw:output_window w p ?n |- _ =>
      let Hn:=fresh in assert (Hn:2<=n) by scalar_arithmetic;
      fsep_apply (lend_window_two w o p n Hw Hn)
     end end end end)
 | progress (
  match goal with |- ?pre |-- ?post =>
   match post with context[out_loan_one ?w ?o ?p] =>
    match pre with context[out_data w o] =>
     match goal with Hw:output_window w p ?n |- _ =>
      let Hn:=fresh in assert (Hn:1<=n) by scalar_arithmetic;
      fsep_apply (lend_window_one w o p n Hw Hn)
     end end end end)].
Print Assumptions lend_window_two.
