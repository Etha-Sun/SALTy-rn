From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import MemoryFacts WindowFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_6 : test_rvv_entail_wit_6.
Proof.
 unfold test_rvv_entail_wit_6;left;k_intro.
 change sizeof(CHAR) with(1:Z);change sizeof(PTR) with(8:Z).
 assert(HI:0<=input_offset).
 { rewrite PreH21;unfold mp_offset_at;pose proof(mp_u64_bounded(input_offset_pre+input_pixel_stride_pre*(output_pixels_pre-output_pixels)));unfold mp_word64 in H;lia. }
 pose proof PreH15 as[Hnd HG];specialize(HG(output_pixels_pre-output_pixels)ltac:(lia)).
 rewrite <-PreH20,<-PreH21 in HG;destruct HG as[[HP HR]HW].
 assert(Hzero:0<=0<mp_pointer_count kernel_elements_pre)by(unfold mp_pointer_count;lia).
 pose proof HP as[Ht[Hn HC]]. specialize(HC 0 Hzero);rewrite Z.mul_0_r,Z.add_0_r in HC.
 pose proof PreH16 as HC031;destruct HC031 as[HO[HA HT]]. specialize(HA(output_pixels_pre-output_pixels)0 ltac:(lia)Hzero).
 rewrite <-PreH20,<-PreH21,Z.mul_0_r,Z.add_0_r in HA.
 assert(Haddr:mp_ptr_get PT input+total_byte_offset=mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset).
 { rewrite PreH33;unfold mp_rvv_row_cursor;rewrite Z.mul_0_r,Z.add_0_r.
   replace(channel_chunk_offset*4)with(4*channel_chunk_offset)by ring.
   symmetry;apply(mp_c031_channel_address _ _ _ channels_pre HI);[lia|exact HA]. }
 specialize(HR 0 Hzero);destruct HR as[Hwin Hpad].
 rewrite Z.mul_0_r,Z.add_0_r in Hwin.
 assert(Hwindow:mp_window F (mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset) vl).
 { unfold mp_rvv_row_cursor;rewrite Z.mul_0_r,Z.add_0_r.
   eapply mp_window_suffix;[exact Hwin|lia|lia|lia]. }
 rewrite PreH32,Z.mul_0_l,Z.add_0_r.
 sep_apply(proj2(mp_ptr_data_pop PT input HC)).
 rewrite(mp_read_view F (mp_rvv_row_cursor PT input input_offset 0 channel_chunk_offset) vl ltac:(lia) Hwindow).
 let allocation:=eval unfold Types.UndefStructPredvfloat32m8_t in(Types.UndefStructPredvfloat32m8_t &( "vacc" ))in
 let capacity:=lazymatch allocation with UIntArray.undef_full _ ?n=>n end in
 assert(Halloc:Types.UndefStructPredvfloat32m8_t &( "vacc" )=
 UIntArray.undef_full &(( &( "vacc" ) )->ₛ "s") capacity)by
 (unfold Types.UndefStructPredvfloat32m8_t;csimpl;reflexivity).
 rewrite Halloc.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_6.
