From Coq Require Import ZArith Lia List Ring.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export RvvStoreBridge KernelAddresses.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac rvv_bounds W := lazymatch goal with
 |-?A|--_=>multimatch A with context[dw_output W ?ST]=>
 sep_apply(dw_output_bounds W ST);Intros end end.
Ltac rvv_weight_addresses D base vl :=
 replace(dw_weights D+(4*base+vl)*4)with(dw_weights D+16*base+4*vl)in * by ring;
 replace(dw_weights D+(4*base+2*vl)*4)with(dw_weights D+16*base+8*vl)in * by ring;
 replace(dw_weights D+(4*base+3*vl)*4)with(dw_weights D+16*base+12*vl)in * by ring;
 replace(dw_weights D+4*base*4)with(dw_weights D+16*base)in * by ring.
Ltac rvv_store_progress := lazymatch goal with
 |-dw_result_related ?W ?D ?O(dw_B_inner_progress ?vf ?F ?P ?D ?base ?vl (?pixel+1)?lo ?hi ?O)_=>
 rvv_weight_addresses D base vl;
 eapply(rb_pixel_step vf F P W D base vl pixel lo hi O);try eassumption;lia
end.
Ltac rvv_loop_pure F P W D := first[assumption|reflexivity|rvv_store_progress|
 lazymatch goal with
 | |-?A/\?B=>split;rvv_loop_pure F P W D
 | _=>kernel_pure F P W D end].
Ltac rvv_rewrite_row P D pixel tap :=
 let Hrow:=fresh "Hrow"in
 first[
 let Hg:=fresh in
 assert(Hg:dw_ptr_get P(dw_table D pixel+8*tap)<>dw_zero_ptr D)
 by(rewrite ?Z.mul_0_r,?Z.add_0_r;kernel_ground;congruence);
 pose proof(dw_input_row_offset P D pixel tap Hg)as Hrow;
 rewrite ?Z.mul_0_r,?Z.add_0_r in Hrow;kernel_ground;rewrite ?Hrow
 |let Hg:=fresh in
 assert(Hg:dw_ptr_get P(dw_table D pixel+8*tap)=dw_zero_ptr D)
 by(rewrite ?Z.mul_0_r,?Z.add_0_r;kernel_ground;congruence);
 pose proof(dw_input_row_zero P D pixel tap Hg)as Hrow;
 rewrite ?Z.mul_0_r,?Z.add_0_r in Hrow;kernel_ground;rewrite <-Hrow].
Ltac rvv_rewrite_rows P D pixel :=
 rewrite ?dw_unsigned64;kernel_ground;
 rvv_rewrite_row P D pixel 0;rvv_rewrite_row P D pixel 1;rvv_rewrite_row P D pixel 2.

Ltac rvv_normal_frame :=
 repeat progress lazymatch goal with |-?A|--?B=>
 first[
 multimatch B with context[dw_output ?W ?y]=>
 multimatch A with context[dw_output W ?x]=>
 progress change(dw_output W x)with(dw_output W y) end end
 |multimatch B with context[UIntArray.full ?p ?n ?ys]=>
 multimatch A with context[UIntArray.full p n ?xs]=>
 progress change(UIntArray.full p n xs)with(UIntArray.full p n ys)end end]end;
 source_frame_fast.
