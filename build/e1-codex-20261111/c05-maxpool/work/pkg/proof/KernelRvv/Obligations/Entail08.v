From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import MemoryFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_8 : test_rvv_entail_wit_8.
Proof. unfold test_rvv_entail_wit_8;left;k_intro.
 match goal with HG:mp_geometry_any F ?Um PT W output_pixels_pre kernel_elements_pre channels_pre input_pre input_offset_pre input_pixel_stride_pre input_increment_pre output_pre output_increment_pre |- _=>
 pose proof(proj1(proj1(proj2 HG (output_pixels_pre-output_pixels) ltac:(lia))))as HT end.
 match goal with Hi:input=mp_table_at _ _ _ |- _=>rewrite <-Hi in HT end.
 change sizeof(PTR)with(8:Z)in *.
 match goal with Hp:k_ptr_base=input |- _=>rewrite Hp in * end.
 assert(HK:0<=kernel_elements_pre)by(match goal with H:mp_word64 kernel_elements_pre |- _=>unfold mp_word64 in H;lia end).
 unfold mp_input_mem;sepcon_assoc_change.
 sep_apply(mp_pointer_table_bounds_K PT input kernel_elements_pre HK HT);Intros.
 assert(Ek:unsigned_last_nbits(k+3)64=k+3)by(apply unsigned_last_nbits_eq;unfold mp_pointer_count in *;lia).
 rewrite Ek in *.
 assert(Hnew:mp_ptr_present PT(input+k*8)).
 { destruct HT as[Ht[Hn HC]]. replace(input+k*8)with(input+8*k)by ring.
 apply HC;unfold mp_pointer_count;lia. }
 try unfold mp_input_mem;rewrite(mp_ptr_data_pop PT _ Hnew).
 Exists V_2;entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_8.
