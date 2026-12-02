Proof.
 unfold test_rvv_entail_wit_4_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 match goal with H:div_ok _ X Y |- _ => pose proof H as Hshape end.
 destruct Hshape as[HX[HY Hok]].
 set(k:=Z.quot batch_pre 4-n_2) in *.
 assert(HAi:Z.quot(input_a_2-input_a_pre)4=k).
 { replace(input_a_2-input_a_pre)with(k*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 assert(HBi:Z.quot(input_b_2-input_b_pre)4=k).
 { replace(input_b_2-input_b_pre)with(k*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 rewrite HAi,HBi.
 replace(sublist k (Z.quot batch_pre 4+3) X)with(sublist k(Zlength X)X)by(rewrite HX;reflexivity).
 replace(sublist k (Z.quot batch_pre 4+3) Y)with(sublist k(Zlength Y)Y)by(rewrite HY;reflexivity).
 rewrite rvv_div_block by lia.
 replace output_2 with(output_pre+k*4)by lia.
 fsep_apply (join_div_block output_pre k retval_2 X Y (div_piece k retval_2 X Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 replace(Z.quot batch_pre 4-(n_2-retval_2))with(k+retval_2)by(unfold k;lia).
 entailer!;unfold k in *;lia.
Qed.
