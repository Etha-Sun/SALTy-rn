From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export RvvChunkProgress RvvKernelTactics.
Local Open Scope Z_scope.
Ltac rvv_chunk_pure F P W D := first[assumption|reflexivity|
 lazymatch goal with
 | Hv:vsl_ok ?lanes ?vf |-dw_result_related _ _ _(dw_B_progress _ _ _ _(?base+?vl)_ _ _)_=>
   rvv_weight_addresses D base vl;
   replace(base*4)with(4*base)in * by ring;
   eapply rb_chunk_finish with(N:=lanes);try eassumption;try lia;
   unfold vsl_app;f_equal;lia
 | |-dw_B_cursor ?vf ?total (?base+vsl_app ?vf ?rem)=>
   replace(vsl_app vf rem)with(vf(total-base))by(unfold vsl_app;f_equal;lia);
   apply cursor_step;[assumption|lia]
 | |-?A/\?B=>split;rvv_chunk_pure F P W D
 | _=>lia end].
