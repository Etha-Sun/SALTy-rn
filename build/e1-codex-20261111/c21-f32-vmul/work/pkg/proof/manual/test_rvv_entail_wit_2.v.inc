Proof.
 unfold test_rvv_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH21 as Hshape;destruct Hshape as [HX [HY Hok]].
 assert(HAi:Z.quot(input_a-input_a_pre)4=k_2).
 { replace(input_a-input_a_pre)with(k_2*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 assert(HBi:Z.quot(input_b-input_b_pre)4=k_2).
 { replace(input_b-input_b_pre)with(k_2*4)by lia. rewrite Z.quot_mul by lia. reflexivity. }
 rewrite HAi,HBi.
 replace(sublist k_2 (Z.quot batch_pre 4+3) X)with(sublist k_2(Zlength X)X)by(rewrite HX;reflexivity).
 replace(sublist k_2 (Z.quot batch_pre 4+3) Y)with(sublist k_2(Zlength Y)Y)by(rewrite HY;reflexivity).
 rewrite rvv_mul_block by lia.
 replace output with(output_pre+k_2*4)by lia.
 fsep_apply (join_mul_block output_pre k_2 retval X Y (mul_piece k_2 retval X Y) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 Exists(k_2+retval). entailer!;lia.
Qed.
