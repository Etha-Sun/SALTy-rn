From Coq Require Import ZArith Lia List Ring.
From Dwconv Require Export SourceWindowTactics OutputAddress OutputProgress ArrayLanes ChunkProgress IntegerBridge.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac kernel_ground :=
 try change(8*1)with 8 in *;try change(8*2)with 16 in *;
 try change(2*8)with 16 in *;try change(1*8)with 8 in *.
Ltac kernel_window F P W D :=
 lazymatch goal with
 | |-dw_write_window _ (dw_output_at _ ?pixel+4*?base+2*4) ?n=>
 replace(dw_output_at D pixel+4*base+2*4)with(dw_output_at D pixel+4*(base+2))by ring;
 source_window F P W D
 | |-dw_window _ (dw_input_row ?Pm ?Dm ?pixel ?tap+?base*4) ?n=>
 replace(dw_input_row Pm Dm pixel tap+base*4)with(dw_input_row Pm Dm pixel tap+4*base)by ring;source_window F P W D
 | _=>source_window F P W D end.
Ltac kernel_pure F P W D := first[assumption|reflexivity|
 lazymatch goal with
 | |-dw_window _ _ _=>kernel_window F P W D
 | |-dw_write_window _ _ _=>kernel_window F P W D
 | |-?A/\?B=>split;kernel_pure F P W D
 | _=>lia end].
Ltac kernel_frame F P W D :=
 repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;
 [unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D
 |source_simple_frame].

Ltac kernel_row_address := lazymatch goal with
| |- _=dw_input_row ?Pm ?Dm ?pixel 0 =>first[
 apply dw_input_row_offset0;kernel_ground;congruence
 |symmetry;let Hz:=fresh in pose proof(dw_input_row_zero Pm Dm pixel 0)as Hz;
  rewrite Z.mul_0_r,Z.add_0_r in Hz;apply Hz;kernel_ground;congruence]
| |- _=dw_input_row ?Pm ?Dm ?pixel ?tap=>first[
 apply(dw_input_row_offset Pm Dm pixel tap);kernel_ground;congruence
 |symmetry;apply(dw_input_row_zero Pm Dm pixel tap);kernel_ground;congruence]
end.
Ltac kernel_weights D base vl :=
 try replace(dw_weights D+4*base*4+vl*4)with(dw_weights D+(4*base+vl)*4)in * by ring;
 try replace(dw_weights D+4*base*4+(vl+vl)*4)with(dw_weights D+(4*base+2*vl)*4)in * by ring;
 try replace(dw_weights D+4*base*4+(vl+vl+vl)*4)with(dw_weights D+(4*base+3*vl)*4)in * by ring.
