"""Proofs tied to the actual NEON body obligations."""
BODIES={
 'test_neon_entail_wit_1':r'''right. intros. cvt_norm. cvt_sub.
 rewrite sublist_empty0,cvt_values_nil. entailer!.''',
 'test_neon_entail_wit_2':r'''right. intros. cvt_norm. cvt_words.
 fold (neon_values (n_vld1_s8 (win_get (batch_pre-batch) 8 A)) izp m ozp).
 unfold win_get. rewrite neon_store_correct by (try apply cvt_input_sublist; try assumption; try lia; rewrite Zlength_sublist by lia;lia).
 rewrite (sublist_complete (sublist (batch_pre-batch) (batch_pre-batch+8) A) 8) by (rewrite Zlength_sublist by lia;lia).
 rewrite values_prefix_extend by lia.
 replace (batch_pre-(batch-8*1)) with (batch_pre-batch+8) by ring.
 entailer!; f_equal; f_equal; lia.''',
 'test_neon_entail_wit_3':r'''intros. cvt_norm. cvt_words.
 assert (HB:batch=1\/batch=2\/batch=3\/batch=4\/batch=5\/batch=6\/batch=7) by lia.
 destruct HB as [HB|[HB|[HB|[HB|[HB|[HB|HB]]]]]]; subst batch.
 - neon_tail_case 1 0 0 k_2.
 - neon_tail_case 0 2 0 k_2.
 - neon_tail_case 1 2 0 k_2.
 - neon_tail_case 0 0 4 k_2.
 - neon_tail_case 1 0 4 k_2.
 - neon_tail_case 0 2 4 k_2.
 - neon_tail_case 1 2 4 k_2.
''',
 'test_neon_partial_solve_wit_135':r'''intro Hpart; clear Hpart. cvt_fast. all: try rewrite <-byte_array_undef_cast; try cvt_array_eq.'''
}

for idx,sz,parts in [(1,7,(4,2,1)),(2,3,(0,2,1)),(3,5,(4,0,1)),(4,1,(0,0,1)),(5,6,(4,2,0)),(6,2,(0,2,0)),(7,4,(4,0,0))]:
 b4,b2,b1=parts
 BODIES[f'test_neon_return_wit_{idx}']=rf'''right. intros. cvt_norm. cvt_words.
 replace b4 with {b4} in * by lia; replace b2 with {b2} in * by lia; replace b1 with {b1} in * by lia.
 replace batch with {sz} in * by lia.
 replace ({b4}+{b2}+{b1}) with ({sz}:Z) in * by reflexivity.

 neon_tail_values.
 rewrite neon_store_expanded by (try apply cvt_input_sublist;try assumption;try lia;unfold win_get;rewrite Zlength_sublist by lia;lia).
 repeat rewrite sublist_cvt_window_bounds by lia.
 repeat rewrite Z.add_0_r. repeat rewrite Z.add_0_l.
 repeat rewrite values_prefix_between by lia.
 entailer!; repeat f_equal; lia.
 '''
