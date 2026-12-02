From ArgmaxPool Require Export CursorFacts AddressNorm FastFrame.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Ltac normalize_row_cursors :=
 repeat match goal with
 | HV:pool_valid ?E |-context[unsigned_last_nbits (unsigned_last_nbits (row_ptr ?E ?pix ?row)64+u64(offset_at ?E ?pix+?ch*4))64]=>
 rewrite(row_native_address E pix row ch HV ltac:(lia) ltac:(lia) ltac:(lia))
 end.
Ltac opaque_subst := with_strategy opaque [VektoRvv.RvvModel.rv_vle_f32_list VektoRvv.RvvModel.rv_vmfgt_vv_list VektoRvv.RvvModel.rv_vmerge_vvm_list VektoRvv.RvvModel.rv_vmerge_vxm_list ArgmaxPool.PoolEnv.prefix_output ArgmaxPool.PoolEnv.prefix_index ArgmaxPool.PoolEnv.row_window ArgmaxPool.PoolEnv.pool_value ArgmaxPool.PoolEnv.pool_u32] (subst).
