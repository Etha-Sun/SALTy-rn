Proof.
  unfold test_neon_return_wit_4. left. pre_process.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
  destruct (aligned_tail_cases batch ltac:(lia) ltac:(assumption)) as [E|[E|[E|E]]];
    subst batch; cbn in *; congruence.
Qed.
