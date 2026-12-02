Proof.
 unfold test_neon_entail_wit_2. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 pose proof PreH24 as Hshape. destruct Hshape as[HX[HY Hok]].
 assert(Hhalf:Z.quot batch_pre 2=2*Z.quot batch_pre 4).
 { pose proof(Z.quot_rem batch_pre 2 ltac:(lia));pose proof(Z.rem_bound_pos batch_pre 2 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch_pre 4 ltac:(lia));lia. }
 rewrite <- PreH12 in *.
 replace(Z.quot batch_pre 4+Z.quot batch_pre 4-Z.quot batch 4)with(Z.quot batch_pre 4+k_2)in * by lia.
 assert(Hn:0<=Z.quot batch 4)by(apply Z.quot_pos;lia).
 assert(Hstep:Z.quot(batch-16)4=Z.quot batch 4-4).
 { pose proof(Z.quot_rem(batch-16)4 ltac:(lia));pose proof(Z.rem_bound_pos(batch-16)4 ltac:(lia) ltac:(lia));pose proof(Z.quot_rem batch 4 ltac:(lia));lia. }
 assert(Hmod:Z.rem(batch-16)4=0).
 { pose proof(Z.quot_rem(batch-16)4 ltac:(lia));pose proof(Z.quot_rem batch 4 ltac:(lia));lia. }
 assert(HR:n_vst1q_f32 R_7=cm_piece 0 k_2 4 (Z.quot batch_pre 4) X Y).
 { rewrite <-store_all_slice. pose proof(neon_real_slice k_2 0 4 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_5 R_7)as Hslice. rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;try lia.
   all:pose proof(Z.quot_rem batch 4 ltac:(lia));lia. }
 assert(HI:n_vst1q_f32 R_8=cm_piece 1 k_2 4 (Z.quot batch_pre 4) X Y).
 { rewrite <-store_all_slice. pose proof(neon_imag_slice k_2 0 4 (Z.quot batch_pre 4) X Y R R_2 R_3 R_4 R_6 R_8)as Hslice. rewrite Z.add_0_r in Hslice. apply Hslice;try eassumption;try lia.
   all:pose proof(Z.quot_rem batch 4 ltac:(lia));lia. }
 rewrite HR,HI.
 sep_apply(all_to_input input_a_pre (Z.quot batch_pre 2+3) X).
 sep_apply(all_to_input input_b_pre (Z.quot batch_pre 2+3) Y).
 replace or with(output_pre+k_2*4)by lia.
 replace oi with((output_pre+Z.quot batch_pre 4*4)+k_2*4)by lia.
 sep_apply(join_cm_block output_pre 0 k_2 4 (Z.quot batch_pre 4) X Y ltac:(lia) ltac:(lia)).
 sep_apply(join_cm_block (output_pre+Z.quot batch_pre 4*4) 1 k_2 4 (Z.quot batch_pre 4) X Y ltac:(lia) ltac:(lia)).
 Exists(k_2+4). entailer!;try lia.
 all:replace(4*4)with 16 by reflexivity.
 all:rewrite Hstep;entailer!;lia.
Qed.
