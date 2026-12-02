Proof.
 unfold test_rvv_entail_wit_3_1. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH16 as Hshape; destruct Hshape as[HX[HY Hok]].
 subst vlmax.
 set(k:=Z.quot batch_pre 4-n-@M@) in *.
 replace(sublist k (Z.quot batch_pre 4+3) X)with(sublist k(Zlength X)X)by(rewrite HX;reflexivity).
 replace(sublist k (Z.quot batch_pre 4+3) Y)with(sublist k(Zlength Y)Y)by(rewrite HY;reflexivity).
 rewrite rvv_div_block by lia.
 replace output with(output_pre+k*4)by lia.
 fsep_apply (join_div_block output_pre k @M@ X Y (div_piece k @M@ X Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 replace(Z.quot batch_pre 4-n)with(k+@M@)by(unfold k;lia).
 replace(n+@M@-@M@)with n by lia.
 entailer!;unfold k in *;lia.
Qed.
