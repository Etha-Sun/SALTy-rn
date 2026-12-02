Proof. unfold test_neon_entail_wit_1; pre_process.
Exists (n_vmovq_n_u32 0).
unfold rs_mask, n_vmovq_n_u32, rep, w32, M32.
rewrite Z.sub_diag. cbn [rs_sum rs_pref rs_mod repeat_Z]. entailer!.
Qed.
