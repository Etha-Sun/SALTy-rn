Proof. unfold test_neon_entail_wit_4;right;pre_process.
assert (Hc:current_batch=0) by lia;subst current_batch.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
rewrite ?Z.sub_0_r in *.
assert (Hnew:rs_mod(rs_sum(n_vpadalq_u16 C_3 W))=rs_mod(rs_pref A (batch_pre-(batch-2048)))).
{ rewrite neon_pair16_sum by assumption.
  transitivity (rs_mod(rs_pref A (batch_pre-batch)+rs_sum W)).
  - apply rs_mod_replace_left;assumption.
  - f_equal;replace (batch_pre-(batch-2048)) with (batch_pre-batch+2048) by ring;lia. }
assert (Hrem:Z.rem (batch_pre-(batch-2048)) 2048=0).
{ replace (batch_pre-(batch-2048)) with ((batch_pre-batch)+2048) by ring.
  rewrite rs_crem_add by lia;assumption. }
rewrite neon_pair16_length. entailer!;lia.
Qed.
