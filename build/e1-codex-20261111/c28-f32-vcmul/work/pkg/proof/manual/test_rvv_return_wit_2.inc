Proof.
 unfold test_rvv_return_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH21 as Hshape. destruct Hshape as[HX[HY Hok]].
 set(k:=i-vl)in *.
 replace(n+i-vl)with(n+k)in * by(unfold k;lia).
 replace(sublist k (2*n+3) X)with(sublist k (Zlength X) X)by(rewrite HX;reflexivity).
 replace(sublist (n+k) (2*n+3) X)with(sublist (n+k) (Zlength X) X)by(rewrite HX;reflexivity).
 replace(sublist k (2*n+3) Y)with(sublist k (Zlength Y) Y)by(rewrite HY;reflexivity).
 replace(sublist (n+k) (2*n+3) Y)with(sublist (n+k) (Zlength Y) Y)by(rewrite HY;reflexivity).
 fold(cm_load k vl X Ta).
 fold(cm_load (n+k) vl X Ti).
 fold(cm_load k vl Y Tb).
 fold(cm_load (n+k) vl Y Tu).
 rewrite rvv_real_block by(unfold k;lia).
 rewrite rvv_imag_block by(unfold k;lia).
 replace(i+ -vl)with k by(unfold k;lia).
 sep_apply(join_cm_block output_pre 0 k vl n X Y ltac:(unfold k;lia) ltac:(lia)).
 sep_apply(join_cm_block out_i 1 k vl n X Y ltac:(unfold k;lia) ltac:(lia)).
 assert(Hi:i=n)by lia.
 replace(k+vl)with n by(unfold k;lia).
 subst i. subst n. subst out_i. entailer!.
Qed.
