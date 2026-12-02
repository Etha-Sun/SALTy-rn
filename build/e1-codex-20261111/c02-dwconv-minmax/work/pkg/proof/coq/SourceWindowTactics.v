From Coq Require Import ZArith Lia Ring.
From Dwconv Require Export SourceTactics.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac source_weight_window F P W D := lazymatch goal with
 | |-dw_window ?F (dw_weights ?D+4*?b*4+?t*4) ?n =>
 replace(dw_weights D+4*b*4+t*4)with(dw_weights D+4*(4*b+t))by ring;
 eapply dw_valid_weight_window with(P:=P)(W:=W);[eassumption|lia|lia|lia]
 | |-dw_window ?F (dw_weights ?D+4*?b*4) ?n =>
 replace(dw_weights D+4*b*4)with(dw_weights D+4*(4*b))by ring;
 eapply dw_valid_weight_window with(P:=P)(W:=W);[eassumption|lia|lia|lia]
 end.
Ltac source_window F P W D := first[
 eapply dw_valid_output_window with(F:=F)(P:=P);[eassumption|lia|lia|lia|lia]
 |eapply dw_valid_row_window with(W:=W);[eassumption|lia|lia|lia|lia|lia]
 |source_weight_window F P W D].
Print Assumptions dw_valid_weight_window.
(* Keep failed frame matching cheap: entailer may unfold floating relations and
   contiguous maps, so invoke it only after the checked loan transformations. *)
Ltac source_frame_fast := repeat progress rewrite <-logic_equiv_andp_assoc;
 first[solve[apply _derivable1_andp_intros;
 [unfold derivable1,andp,coq_prop,truep;intros;repeat first[assumption|split|reflexivity];lia
 |source_simple_frame]]|source_simple_frame].
