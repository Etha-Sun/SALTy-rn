Proof.
 unfold test_neon_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof (Z.quot_rem batch 4 ltac:(lia)) as Hqr.
 replace (batch_pre ÷ 4 - batch ÷ 4) with k_2 in PreH3, PreH2 by lia.
 pose proof (neon_extend output_pre k_2 0 4 X B R R_2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH3 PreH2) as Ho.
 replace (k_2+0) with k_2 in Ho by lia.
 replace (0+4) with 4 in Ho by lia.
 rewrite sublist_self in Ho by (symmetry; unfold n_vst1q_f32; apply Zlength_ngen; lia).
 replace (output_pre+k_2*4) with output in Ho by lia.
 sep_apply Ho. Exists (k_2+4).
 replace (batch-16) with ((batch ÷ 4-4)*4) by lia.
 rewrite ?Z.quot_mul, ?Z.rem_mul by lia. entailer!.
 all: replace (batch-4*4) with ((batch ÷ 4-4)*4) by lia.
 all: rewrite ?Z.quot_mul, ?Z.rem_mul by lia.
 all: first [solve [lia] | apply derivable1_refl].
Qed.
