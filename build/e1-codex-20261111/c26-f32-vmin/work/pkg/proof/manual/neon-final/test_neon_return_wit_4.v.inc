Lemma proof_of_test_neon_return_wit_4 : test_neon_return_wit_4.
Proof.
 unfold test_neon_return_wit_4. left. pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 assert (Hcases : batch=0 \/ batch=4 \/ batch=8 \/ batch=12) by (apply aligned_tail_cases; lia || assumption).
 destruct Hcases as [E|[E|[E|E]]]; subst batch; cbn in *; entailer!.
Qed.
