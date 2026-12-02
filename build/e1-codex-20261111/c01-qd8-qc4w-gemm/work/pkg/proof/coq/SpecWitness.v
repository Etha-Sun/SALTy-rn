(* Nonempty finite-input native call, checked against spec.c::equivalent. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
Require Import PackedModel KernelMemory KernelVectors ObservationFacts VektoRvv.RvvModel NoNanTrace.
Import ListNotations.
Local Open Scope Z_scope.
Definition witness_A:list Z:=[-98;0;0;0;0;0;0;0].
Definition witness_panel:panel:={|sums:=[-64;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];weights:=[4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];scales:=[(of32 1056964608);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0)];biases:=[(of32 3200253952);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0);(of32 0)]|}.
Definition witness_inv:=of32 998244352.
Definition witness_lo:=of32 4286578688.
Definition witness_hi:=of32 2139095040.
Definition witness_O:list output_cell:=[Some(of32 1515870810)].
Theorem spec_witness :
 domain 1 1 1 [witness_panel] 64 /\
 capacity 1 1 64 4096 8192 12288 /\
 capacity 1 1 64 4096 8192 16384 /\
 c017b 1 (-82) witness_A [witness_panel] witness_inv witness_lo witness_hi /\
 output_layout 1 64 /\
 20480<>0 /\
 24576<>0 /\
 Zlength witness_A=a_extent 1 /\
 Zlength witness_O=output_extent 1 64 /\
 panel_wf 1 witness_panel.
Proof.
 repeat split;try(vm_compute;reflexivity);try(vm_compute;lia);try(vm_compute;repeat constructor).
 all:congruence.
Qed.
Print Assumptions spec_witness.
