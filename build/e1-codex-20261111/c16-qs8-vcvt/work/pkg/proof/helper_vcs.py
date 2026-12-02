BODIES={}
for i,v,L in [(1,'x','X'),(2,'y','Y')]:
 BODIES[f'compare_outputs_partial_solve_wit_{i}']=r'''intros; pre_process_default; cvt_norm; cvt_words.
 pose proof (CharArray.full_split_to_missing_i VAR_pre i n_pre LST 0) as HM.
 fsep_apply HM; try solve [dump_pre_spatial;lia].
 unfold StoreCharAsElement.storeA. cvt_norm. cvt_abs.
 entailer_with ltac:(first [reflexivity|assumption|lia]). all:try lia.'''.replace('VAR',v).replace('LST',L)
BODIES['equivalent_partial_solve_wit_3']=r'''intro Hpart;clear Hpart. intros. cvt_norm. cvt_words.
 rewrite !cvt_values_length. rewrite !Zlength_sublist by lia.
 cvt_abs. entailer_with ltac:(first[reflexivity|assumption|lia]).'''
BODIES['equivalent_partial_solve_wit_3_pure']=r'''left. intros. cvt_norm. cvt_words.
 rewrite !cvt_values_length. rewrite !Zlength_sublist by lia.
 entailer_with ltac:(first[reflexivity|assumption|lia]).'''
