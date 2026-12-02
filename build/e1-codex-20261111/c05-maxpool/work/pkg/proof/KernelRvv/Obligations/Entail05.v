From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import MemoryFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_5 : test_rvv_entail_wit_5.
Proof.
 unfold test_rvv_entail_wit_5;left;k_intro.
 change sizeof(FLOAT) with (4:Z);change sizeof(PTR) with (8:Z).
 assert (Haddr:unsigned_last_nbits(input_offset+unsigned_last_nbits(channel_chunk_offset*4)64)64 =mp_u64(input_offset+channel_chunk_offset*4)).
 { unfold mp_u64;rewrite unsigned_unsigned_add_r by lia;reflexivity. }
 assert(HP:mp_ptr_present PT input).
 { destruct PreH21 as [Hnd HG]. specialize(HG (output_pixels_pre-output_pixels) ltac:(lia)).
   destruct HG as [[HP HR] HW]. rewrite <-PreH26 in HP.
   destruct HP as[Ht[Hn HC]]. specialize(HC 0 ltac:(unfold mp_pointer_count;lia)).
   rewrite Z.mul_0_r,Z.add_0_r in HC;exact HC. }
 unfold mp_input_mem;rewrite(mp_ptr_data_pop PT input HP).
 rewrite Z.mul_0_l,Z.add_0_r.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_5.
