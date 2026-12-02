Proof.
 unfold test_neon_return_wit_8. left. pre_process. c29_arith.
 assert (E : batch=0 \/ batch=1 \/ batch=2 \/ batch=3 \/ batch=4 \/ batch=5 \/ batch=6 \/ batch=7) by lia.
 destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst batch; c29_eval_bits;lia.
Qed.
