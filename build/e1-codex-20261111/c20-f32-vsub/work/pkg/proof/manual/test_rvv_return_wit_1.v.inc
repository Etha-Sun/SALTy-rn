Proof.
 unfold test_rvv_return_wit_1. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof (PreH6 n ltac:(lia)) as Hvl. unfold vsetvl_rel in Hvl.
 assert(E:vsl_app vf n=n)by(unfold vsl_app in *;lia). rewrite E in *. assert(retval_2=n)by congruence;subst retval_2.
 match goal with H:sub_ok _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as[HX[HY Hok]].
 set(k:=Z.quot batch_pre 4-n) in *.
 assert(HAi:Z.quot(input_a-input_a_pre)4=k).
 { replace(input_a-input_a_pre)with(k*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 assert(HBi:Z.quot(input_b-input_b_pre)4=k).
 { replace(input_b-input_b_pre)with(k*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 rewrite HAi,HBi.
 replace(sublist k (Z.quot batch_pre 4+3) X)with(sublist k(Zlength X)X)by(rewrite HX;reflexivity).
 replace(sublist k (Z.quot batch_pre 4+3) Y)with(sublist k(Zlength Y)Y)by(rewrite HY;reflexivity).
 rewrite rvv_sub_block by lia.
 replace output with(output_pre+k*4)by lia.
 fsep_apply (join_sub_block output_pre k n X Y (sub_piece k n X Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 rewrite Z.sub_diag,FloatArray.undef_full_empty.
 replace(k+n)with(Z.quot batch_pre 4)by(unfold k;lia).
 entailer!.
Qed.
