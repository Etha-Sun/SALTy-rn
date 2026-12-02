"""Deterministic proofs for the three actual RVV function-body invariant/return goals."""
BODIES={
'test_rvv_entail_wit_1':r'''
left. intros. cvt_norm. cvt_sub. cvt_words.
Exists T_2 0.
rewrite (load_window retval A 0 (batch_pre+7)) by lia.
rewrite sublist_empty0, cvt_values_nil, CharArray.full_empty.
cvt_norm. repeat rewrite Z.add_0_l.
cvt_abs. entailer_with ltac:(first[reflexivity|assumption|lia]).
''',
'test_rvv_entail_wit_2':r'''
left. intros. subst input output input_end negative_multiplier.
cvt_norm. cvt_sub. cvt_words.
Exists T_9 (k_2+vl).
rvv_vector_values izp m ozp.
rewrite (load_window retval A (k_2+vl) (batch_pre+7)) by lia.
rvv_merge output_pre k_2 vl A izp m ozp.
cvt_norm. cvt_abs. entailer_with ltac:(first[reflexivity|assumption|lia]).
all: try lia; try cvt_array_eq.
''',
'test_rvv_return_wit_1':r'''
right. intros. subst input output input_end negative_multiplier.
cvt_norm. cvt_sub. cvt_words.
rvv_vector_values izp m ozp.
rewrite values_prefix_extend by lia.
replace (k+vl) with batch_pre by lia.
entailer_with ltac:(first[reflexivity|assumption|lia]).
'''
}
BODIES['test_rvv_partial_solve_wit_17']=r'''intro Hpart;clear Hpart. cvt_fast.
 pose proof (CharArray.undef_full_split_to_undef_full (output_pre+k) vl (batch_pre-k)) as HM.
 rewrite sizeof_char,Z.mul_1_r in HM. apply HM;lia.'''
BODIES['test_rvv_partial_solve_wit_30']=r'''intro Hpart;clear Hpart. cvt_fast. cvt_array_eq.'''
