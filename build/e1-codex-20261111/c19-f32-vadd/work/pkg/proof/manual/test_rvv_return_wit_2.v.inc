Proof.
 unfold test_rvv_return_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert(n=0)by lia;subst n.
 pose proof PreH17 as Hshape;destruct Hshape as[HX[HY Hok]].
 set(k:=Z.quot batch_pre 4-0-vl0)in *.
 replace(sublist k (Z.quot batch_pre 4+3) X)with(sublist k(Zlength X)X)by(rewrite HX;reflexivity).
 replace(sublist k (Z.quot batch_pre 4+3) Y)with(sublist k(Zlength Y)Y)by(rewrite HY;reflexivity). rewrite rvv_add_block by(unfold k;lia).
 replace output with(output_pre+k*4)by lia.
 fsep_apply (join_add_block output_pre k vl0 X Y (add_piece k vl0 X Y) ltac:(unfold k;lia) ltac:(lia) ltac:(unfold k;lia) ltac:(unfold k;lia) eq_refl).
 replace(k+vl0)with(Z.quot batch_pre 4)by(unfold k;lia).
 entailer!.
Qed.
