Proof.
 unfold test_rvv_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH30 as Hshape. destruct Hshape as[HX[HY Hok]].
 set(k:=i-vl)in *.
 replace(n+i-vl)with(n+k)in * by(unfold k;lia).
 replace(Z.quot (input_a_pre+i*4-input_a_pre) 4)with i by
 (replace (input_a_pre+i*4-input_a_pre) with(i*4)by lia;rewrite Z.quot_mul by lia;reflexivity).
 replace(Z.quot (input_b_pre+i*4-input_b_pre) 4)with i by
 (replace (input_b_pre+i*4-input_b_pre) with(i*4)by lia;rewrite Z.quot_mul by lia;reflexivity).
 replace(Z.quot (ai+i*4-input_a_pre) 4)with (n+i) by
 (replace (ai+i*4-input_a_pre) with((n+i)*4)by lia;rewrite Z.quot_mul by lia;reflexivity).
 replace(Z.quot (bi+i*4-input_b_pre) 4)with (n+i) by
 (replace (bi+i*4-input_b_pre) with((n+i)*4)by lia;rewrite Z.quot_mul by lia;reflexivity).
 replace(sublist k (2*n+3) X)with(sublist k (Zlength X) X)by(rewrite HX;reflexivity).
 replace(sublist (n+k) (2*n+3) X)with(sublist (n+k) (Zlength X) X)by(rewrite HX;reflexivity).
 replace(sublist i (Z.quot batch_pre 2+3) X)with(sublist i (2*n+3) X)by
 (pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch_pre 4 ltac:(lia));f_equal;lia).
 replace(sublist (n+i) (Z.quot batch_pre 2+3) X)with(sublist (n+i) (2*n+3) X)by
 (pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch_pre 4 ltac:(lia));f_equal;lia).
 replace(sublist k (2*n+3) Y)with(sublist k (Zlength Y) Y)by(rewrite HY;reflexivity).
 replace(sublist (n+k) (2*n+3) Y)with(sublist (n+k) (Zlength Y) Y)by(rewrite HY;reflexivity).
 replace(sublist i (Z.quot batch_pre 2+3) Y)with(sublist i (2*n+3) Y)by
 (pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch_pre 4 ltac:(lia));f_equal;lia).
 replace(sublist (n+i) (Z.quot batch_pre 2+3) Y)with(sublist (n+i) (2*n+3) Y)by
 (pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch_pre 4 ltac:(lia));f_equal;lia).
 fold(cm_load k vl X Ta_2).
 fold(cm_load (n+k) vl X Ti_2).
 fold(cm_load k vl Y Tb_2).
 fold(cm_load (n+k) vl Y Tu_2).
 rewrite rvv_real_block by(unfold k;lia).
 rewrite rvv_imag_block by(unfold k;lia).
 replace(i+ -vl)with k by(unfold k;lia).
 sep_apply(join_cm_block output_pre 0 k vl n X Y ltac:(unfold k;lia) ltac:(lia)).
 sep_apply(join_cm_block out_i 1 k vl n X Y ltac:(unfold k;lia) ltac:(lia)).
 Exists T_11 T_9 T_7 T_5.
 replace(k+vl)with i by(unfold k;lia).
 replace(i+retval_2-retval_2)with i by lia.
 replace(n+(i+retval_2)-retval_2)with(n+i)by lia.
 entailer!;try(unfold k in *;lia).
 replace(n-i+vl-vl)with(n-i)by lia.
 replace(n-(i+retval_2)+retval_2)with(n-i)by lia. entailer!.
Qed.
