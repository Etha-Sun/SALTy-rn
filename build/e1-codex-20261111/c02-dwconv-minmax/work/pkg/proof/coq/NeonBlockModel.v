From Coq Require Import ZArith Lia Ring List.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Import SourceFacts Schedules.
Local Open Scope Z_scope.
Lemma dw_packed4_at : forall F D base j tap,base mod 4=0 ->0<=j<4 ->
 packed4_weight(dw_bitmem F)D(base+j)tap=
 bits_of_fp32(dw_get F(dw_weights D+16*base+16*tap+4*j)).
Proof.
 intros F D base j tap Hbase Hj. unfold packed4_weight,dw_bitmem,dw_weights.
 pose proof(Z.div_mod base 4 ltac:(lia)).
 pose proof(Z.div_mod(base+j)4 ltac:(lia)).
 pose proof(Z.mod_pos_bound(base+j)4 ltac:(lia)).
 f_equal;f_equal;lia.
Qed.
Lemma dw_neon_lane_at : forall F P D pixel base j lo hi,base mod 4=0 ->0<=j<4 ->
 a_value(dw_bitmem F)(dw_ptr_get P)D pixel(base+j)(bits_of_fp32 lo)(bits_of_fp32 hi)=
 neon_lane(bits_of_fp32(dw_get F(dw_weights D+16*base+4*j)))
 (bits_of_fp32(dw_get F(dw_input_row P D pixel 0+4*base+4*j)))
 (bits_of_fp32(dw_get F(dw_weights D+16*base+16+4*j)))
 (bits_of_fp32(dw_get F(dw_input_row P D pixel 1+4*base+4*j)))
 (bits_of_fp32(dw_get F(dw_weights D+16*base+32+4*j)))
 (bits_of_fp32(dw_get F(dw_input_row P D pixel 2+4*base+4*j)))
 (bits_of_fp32(dw_get F(dw_weights D+16*base+48+4*j)))
 (bits_of_fp32 lo)(bits_of_fp32 hi).
Proof.
 intros F P D pixel base j lo hi Hbase Hj. unfold a_value.
 repeat rewrite dw_packed4_at by assumption.
 unfold dw_bitmem.
 replace(input_row(dw_ptr_get P)D pixel 0+4*(base+j))with(dw_input_row P D pixel 0+4*base+4*j)by(unfold dw_input_row;ring).
 replace(input_row(dw_ptr_get P)D pixel 1+4*(base+j))with(dw_input_row P D pixel 1+4*base+4*j)by(unfold dw_input_row;ring).
 replace(input_row(dw_ptr_get P)D pixel 2+4*(base+j))with(dw_input_row P D pixel 2+4*base+4*j)by(unfold dw_input_row;ring).
 unfold dw_weights. change(16*0)with 0. rewrite Z.add_0_r. reflexivity.
Qed.
Print Assumptions dw_neon_lane_at.
