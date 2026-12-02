Proof.
 unfold test_rvv_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 match goal with H:sqrt_ok _ X |- _=>pose proof H as Hshape end.
 destruct Hshape as[HX Hok].
 replace(sublist(i-vl)(Z.quot batch_pre 4+3)X)with(sublist(i-vl)(Zlength X)X)by(rewrite HX;reflexivity).
 rewrite rvv_sqrt_block by lia.
 replace(i+-vl)with(i-vl)by lia.
 fsep_apply(join_sqrt_block output_pre (i-vl) vl X (sqrt_piece(i-vl)vl X) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
 Exists T_2.
 replace(i+retval_2-retval_2)with i by lia.
 replace(i-vl+vl)with i by lia.
 replace(n-i+vl-vl)with(n-i)by lia.
 replace(n-(i+retval_2)+retval_2)with(n-i)by lia.
 replace(input_pre+i*4-input_pre)with(i*4)by lia.
 rewrite Z.quot_mul by lia.
 replace(i-vl+vl)with i by lia.
 entailer!;try lia;apply derivable1_refl.
Qed.
