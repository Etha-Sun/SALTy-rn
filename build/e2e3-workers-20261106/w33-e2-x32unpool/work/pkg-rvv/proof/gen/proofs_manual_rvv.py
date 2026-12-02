"""dev: hand-written proof bodies of the manual VCs (VLEN independent; names are those QCP generates for this unit)."""

PROOFS = {}

PROOFS['entail_wit_1'] = '''
  assert (HK : 0 < Zlength Off) by lia.
  pose proof (PreH11 0 ltac:(lia)) as Hw0.
  replace (kernel_elements_pre - kernel_elements_pre) with 0 by lia.
  replace (0 + 1) with 1 by lia.
  replace (kernel_elements_pre - (kernel_elements_pre - 1)) with 1 by lia.
  entailer!.
  - rewrite fills_sub0.
    rewrite (Znth_unpool_tab yb Off 0 ltac:(lia)).
    replace (yb + 4 * Znth 0 Off 0) with (yb + Znth 0 Off 0 * sizeof_front_end_type FET_uint) by (rewrite sizeof_uint; lia).
    sep_apply (uint_carve yb N Out (Znth 0 Off 0) channels_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    cancel.
  - assert (HT : T = (@nil Z)).
    { destruct T as [|t T']; [reflexivity|].
      rewrite Zlength_cons in PreH1. pose proof (Zlength_nonneg T'). lia. }
    rewrite HT. apply app_nil_r.
  - apply Znth_unpool_tab. lia.'''

PROOFS['entail_wit_2'] = '''
  replace (channels_pre - channels_pre) with 0 by lia.
  entailer!.
  all: first [ reflexivity | (sep_apply uint_full0; sep_apply (UIntArray.undef_full_split_to_undef_full o retval channels_pre ltac:(lia)); cancel) ].'''

PROOFS['entail_wit_4'] = '''
  sep_apply (UIntArray.undef_full_split_to_undef_full o retval c ltac:(lia)).
  cancel.'''

PROOFS['entail_wit_3'] = '''
  replace (kernel_elements_pre - kernel_elements) with j_2 by lia.
  pose proof (vsl_le @L@ vf c n PreH22 PreH11 PreH9 PreH10) as Hn64.
  entailer!.
  rewrite (vse_vmv_rep @L@ n fill_pre ltac:(lia)).
  replace (channels_pre - (c - n)) with (d_2 + n) by lia.
  replace o with (yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint + d_2 * sizeof_front_end_type FET_uint) by (rewrite sizeof_uint; lia).
  sep_apply (uint_merge_rep (yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint) d_2 n fill_pre ltac:(lia) ltac:(lia)).
  cancel.'''

PROOFS['entail_wit_6'] = '''
  assert (HW : unpool_win_ok Off channels_pre N) by assumption.
  assert (HZ : Zlength Out = N) by assumption.
  assert (HK : Zlength Off = kernel_elements_pre) by assumption.
  assert (Hc0 : c = 0) by assumption. subst c.
  assert (Hd2 : d_2 = channels_pre - 0) by assumption.
  assert (Hj3 : 0 <= j_3 < Zlength Off) by lia.
  pose proof (HW j_3 Hj3) as Hw3.
  pose proof (Zlength_fills_win Out Off channels_pre fill_pre N j_3 HW HZ ltac:(lia) ltac:(lia)) as HF.
  replace (kernel_elements_pre - kernel_elements + 1) with (j_3 + 1) by lia.
  rewrite (fills_snoc Out Off channels_pre fill_pre j_3 Hj3).
  rewrite (set_range_split _ N (Znth j_3 Off 0) channels_pre fill_pre HF ltac:(lia) ltac:(lia) ltac:(lia)).
  replace d_2 with channels_pre by lia.
  rewrite UIntArray.undef_full_empty.
  sep_apply (uint_uncarve yb N (sublist 0 (Znth j_3 Off 0) (fills Out (sublist 0 j_3 Off) channels_pre fill_pre))
     (rep fill_pre channels_pre) (sublist (Znth j_3 Off 0 + channels_pre) N (fills Out (sublist 0 j_3 Off) channels_pre fill_pre))
     (Znth j_3 Off 0) channels_pre ltac:(lia) ltac:(lia) ltac:(lia)).
  cancel.'''

PROOFS['entail_wit_8'] = '''
  assert (HW : unpool_win_ok Off channels_pre N) by assumption.
  assert (HZ : Zlength Out = N) by assumption.
  assert (HK : Zlength Off = kernel_elements_pre) by assumption.
  replace (kernel_elements_pre - kernel_elements) with j_2 by lia.
  replace (kernel_elements_pre - j_2 - (kernel_elements_pre - (j_2 + 1))) with 1 by lia.
  assert (Hj2 : 0 <= j_2 < Zlength Off) by lia.
  pose proof (HW j_2 Hj2) as Hw.
  pose proof (Zlength_fills_win Out Off channels_pre fill_pre N j_2 HW HZ ltac:(lia) ltac:(lia)) as HF.
  pose proof (Zlength_unpool_tab yb Off) as HT.
  entailer!.
  - replace (Znth 0 (sublist j_2 kernel_elements_pre (unpool_tab yb Off)) 0) with (yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint).
    2: { rewrite <- HK. rewrite Znth_sub_tab by lia. rewrite sizeof_uint. lia. }
    sep_apply (uint_carve yb N (fills Out (sublist 0 j_2 Off) channels_pre fill_pre) (Znth j_2 Off 0) channels_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    cancel.
  - apply tab_snoc_L; lia.
  - apply sublist_sublist_L; lia.
  - rewrite <- HK. apply Znth_sub_tab. lia.'''

SCAT_FACTS = '''
  assert (HW : unpool_win_ok Off channels_pre N) by assumption.
  assert (HZ : Zlength Out = N) by assumption.
  assert (HI : Zlength I = channels_pre) by assumption.
  assert (HX : Zlength X = channels_pre) by assumption.
  assert (HK : Zlength Off = kernel_elements_pre) by assumption.
  assert (HIdx : unpool_idx_ok I kernel_elements_pre) by assumption.
  assert (HV : 0 < channels_pre) by assumption.
  assert (HY : yb + 4 * N <= two64) by assumption.
  assert (HY0 : 0 <= yb) by assumption.
  pose proof (Zlength_unpool_tab yb Off) as HT.
'''

SCAT_PURE = '''
  all: first [ lia
    | (replace (kernel_elements_pre - kernel_elements) with kernel_elements_pre by lia; apply sublist_self; lia)
    | (rewrite Znth_unpool_tab by lia; unfold two64 in *; lia)
    | (apply Znth_unpool_tab; lia)
    | (unfold two64 in *; lia) ].'''

PROOFS['entail_wit_12'] = SCAT_FACTS + '''
  assert (Ht : t_3 = channels_pre - channels) by assumption.
  replace (channels_pre - channels) with t_3 by lia.
  assert (Htr : 0 <= t_3 < Zlength I) by lia.
  pose proof (HIdx t_3 Htr) as Hi.
  pose proof (HW (Znth t_3 I 0) ltac:(lia)) as Hwi.
  assert (Hi2 : 0 <= Znth t_3 I 0 < Zlength Off) by lia.
  entailer!.
  1: { subst input index.
    unfold InUIntArray.full, IdxUIntArray.full, InUIntArray.missing_i, IdxUIntArray.missing_i.
    pose proof (Zlength_scat_L Off X I (fills Out Off channels_pre fill_pre) t_3 N (Zlength_fills_all Out Off channels_pre fill_pre N HW HZ ltac:(lia))) as HS.
    sep_apply (uint_at index_pre t_3 channels_pre I ltac:(lia)).
    sep_apply (uint_at input_pre t_3 channels_pre X ltac:(lia)).
    sep_apply (uint_at yb (Znth (Znth t_3 I 0) Off 0 + t_3) N (scat Off X I (fills Out Off channels_pre fill_pre) t_3) ltac:(lia)).
    replace (Znth (Znth t_3 I 0) (unpool_tab yb Off) 0 + offset) with (yb + (Znth (Znth t_3 I 0) Off 0 + t_3) * sizeof_front_end_type FET_uint).
    2: { rewrite Znth_unpool_tab by lia. rewrite sizeof_uint. lia. }
    cancel. }''' + SCAT_PURE

PROOFS['entail_wit_10'] = SCAT_FACTS + '''
  assert (Hke : kernel_elements = 0) by assumption.
  replace (channels_pre - channels_pre) with 0 by lia.
  assert (Hj : j_2 = kernel_elements_pre) by lia.
  assert (Htr : 0 <= 0 < Zlength I) by lia.
  pose proof (HIdx 0 Htr) as Hi.
  pose proof (HW (Znth 0 I 0) ltac:(lia)) as Hwi.
  assert (Hi2 : 0 <= Znth 0 I 0 < Zlength Off) by lia.
  entailer!.
  1: { replace (kernel_elements_pre - j_2) with 0 by lia.
    sep_apply (ptr_full0 os (sublist j_2 kernel_elements_pre (unpool_tab yb Off))).
    rewrite Hj. rewrite (sublist_self Off kernel_elements_pre ltac:(lia)).
    unfold InUIntArray.full, IdxUIntArray.full, InUIntArray.missing_i, IdxUIntArray.missing_i.
    rewrite scat_zero_L.
    sep_apply (uint_at index_pre 0 channels_pre I ltac:(lia)).
    sep_apply (uint_at input_pre 0 channels_pre X ltac:(lia)).
    sep_apply (uint_at yb (Znth (Znth 0 I 0) Off 0 + 0) N (fills Out Off channels_pre fill_pre) ltac:(lia)).
    replace (Znth (Znth 0 I 0) (unpool_tab yb Off) 0 + 0) with (yb + (Znth (Znth 0 I 0) Off 0 + 0) * sizeof_front_end_type FET_uint).
    2: { rewrite Znth_unpool_tab by lia. rewrite sizeof_uint. lia. }
    replace (index_pre + 0 * sizeof_front_end_type FET_uint) with index_pre by lia.
    replace (input_pre + 0 * sizeof_front_end_type FET_uint) with input_pre by lia.
    cancel. }''' + SCAT_PURE

PROOFS['entail_wit_11'] = SCAT_FACTS + '''
  assert (Ht : t = channels_pre - channels) by assumption.
  assert (Htr : 0 <= t < Zlength I) by lia.
  pose proof (HIdx t Htr) as Hi.
  pose proof (HW (Znth t I 0) ltac:(lia)) as Hwi.
  assert (Hi2 : 0 <= Znth t I 0 < Zlength Off) by lia.
  replace (channels_pre - (channels - 1)) with (t + 1) by lia.
  entailer!.
  1: { subst input index.
    unfold InUIntArray.full, IdxUIntArray.full, InUIntArray.missing_i, IdxUIntArray.missing_i.
    rewrite (scat_succ_L Off X I (fills Out Off channels_pre fill_pre) t ltac:(lia)).
    replace (Znth (Znth t I 0) (unpool_tab yb Off) 0 + offset) with (yb + (Znth (Znth t I 0) Off 0 + t) * sizeof_front_end_type FET_uint).
    2: { rewrite Znth_unpool_tab by lia. rewrite sizeof_uint. lia. }
    sep_apply (uint_back yb (Znth (Znth t I 0) Off 0 + t) N (scat Off X I (fills Out Off channels_pre fill_pre) t) (Znth t X 0) ltac:(lia)).
    sep_apply (uint_back input_pre t channels_pre X (Znth t X 0) ltac:(lia)).
    sep_apply (uint_back index_pre t channels_pre I (Znth t I 0) ltac:(lia)).
    rewrite !replace_Znth_Znth.
    cancel. }
  all: try lia.
  all: try (f_equal; lia).
  all: try (rewrite sizeof_uint).
  all: try (rewrite unsigned_last_nbits_eq).
  all: try lia.
  assert (H264 : 2 ^ 64 = 18446744073709551616) by reflexivity.
  unfold two62 in *.
  all: try (rewrite H264).
  all: try (split; lia).'''

PROOFS['partial_solve_wit_5_pure'] = '''
  entailer!.
  all: try lia.
  all: try vc_vsl.'''

PROOFS['return_wit_1'] = '''
  unfold unpool_ref.
  replace (channels_pre - channels_2) with channels_pre by lia.
  entailer!.'''

PROOFS['entail_wit_7'] = '''
  replace (kernel_elements_pre - (kernel_elements - 1)) with (kernel_elements_pre - kernel_elements + 1) by lia.
  entailer!.
  all: try reflexivity.
  replace (kernel_elements_pre - kernel_elements + 1 - 1) with j_2 by lia.
  lia.'''
