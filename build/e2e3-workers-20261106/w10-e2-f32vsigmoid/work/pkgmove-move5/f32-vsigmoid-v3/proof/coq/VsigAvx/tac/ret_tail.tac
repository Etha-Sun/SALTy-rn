  unfold @W@; right; intros.
  match goal with H : batch = _ |- _ => assert (Hsr : Z.shiftr batch 2 = r) by (rewrite H; match goal with H2 : r = _ |- _ => rewrite H2 end; reflexivity) end.
  rewrite Hsr in *.
  match goal with H : r = _ |- _ => subst r end.
  repeat rewrite sizeof_float in *.
  pose proof (Zlength_nonneg A) as HA0.
  chunkrw.
  mtail.
  match goal with |- context [agen ?rr (fun j => of32 (Znth j (avx_chain ?T0 (avx_maskload_list (avx_prefix_mask_list ?m) ?S)) 0))] =>
    sep_apply (ret_core A (Z.shiftr batch_pre 2) k rr input_pre output_pre input output (avx_chain T0 (avx_maskload_list (avx_prefix_mask_list m) S))
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      (ret_lane A (Z.shiftr batch_pre 2) k rr T0 m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) end.
  entailer!.
