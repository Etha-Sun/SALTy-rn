Proof.
  unfold test_rvv_return_wit_3. right. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  assert (HXlen : Zlength X = batch_pre ÷ 4).
  { match goal with H : lrelu_ok _ _ _ |- _ => unfold lrelu_ok in H; destruct H as [Hlen _]; lia end. }
  assert (Hv : retval_2 = batch_pre ÷ 4).
  { rewrite PreH6. apply (vsl_app_small @N@ vf); assumption || lia. }
  subst retval_2. rewrite Hv. rewrite Z.sub_diag, Z.quot_0_l by lia.
  rewrite rv_lrelu_block_slice by lia.
  rewrite ?Z.add_0_l, ?Z.sub_diag, FloatArray.undef_full_empty. cancel; entailer!.
Qed.
