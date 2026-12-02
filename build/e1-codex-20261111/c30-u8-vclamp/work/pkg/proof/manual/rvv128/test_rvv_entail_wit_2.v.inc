Proof.
 unfold test_rvv_entail_wit_2;right;pre_process.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 csimpl. entailer!.
 - replace (k_2 + vl + batch - vl - batch) with k_2 by lia.
   replace (k_2 + vl + batch - retval_2 - (batch-retval_2)) with (k_2+vl) by lia.
   rewrite (c30_rvv_store vl k_2 lo hi V_2 L0 T_3 T_4) by assumption || lia.
   apply c30_prefix_append;lia.
 - subst in_ptr.
   replace (input_pre + (k_2+vl)*1 - input_pre) with (k_2+vl) by lia.
   replace (k_2 + vl + batch - retval_2 - (batch-retval_2)) with (k_2+vl) by lia.
   apply c30_load_active;lia.
Qed.
