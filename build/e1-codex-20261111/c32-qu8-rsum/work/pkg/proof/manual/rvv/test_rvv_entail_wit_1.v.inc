Proof. unfold test_rvv_entail_wit_1;right;pre_process;rvv_empty_tails.
rewrite rvv_zero32_head by lia.
rewrite Z.sub_diag,rs_prefix_zero,Zlength_vmv_v_x by lia.
entailer!;reflexivity.
Qed.
