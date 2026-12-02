Proof. unfold test_neon_entail_wit_5; right; pre_process.
assert (Hrem:Z.rem batch_pre 2048=batch) by (apply rs_crem2048;lia).
rewrite Hrem, ?neon_zero16_sum, ?neon_zero16_length.
rewrite Z.sub_diag. cbn. rewrite ?Z.add_0_r. entailer!;try lia;exact neon_zero16_bound.
Qed.
