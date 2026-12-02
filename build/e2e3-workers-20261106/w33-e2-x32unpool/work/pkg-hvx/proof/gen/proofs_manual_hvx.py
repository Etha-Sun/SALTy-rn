"""dev: hand-written proof bodies of the manual VCs of the x86 unit."""

PROOFS = {}

FACTS = '''
  assert (HW : unpool_win_ok Off channels_pre N) by assumption.
  assert (HZ : Zlength Out = N) by assumption.
  assert (HK : Zlength Off = kernel_elements_pre) by assumption.
  assert (HV : 0 < channels_pre) by assumption.
  pose proof (Zlength_unpool_tab yb Off) as HT.
'''

# the window J (already written completely): put the three pieces of the output array back
WIN_CLOSE = '''
  assert (HjJ : 0 <= @J@ < Zlength Off) by lia.
  pose proof (HW @J@ HjJ) as HwJ.
  pose proof (Zlength_fills_win Out Off channels_pre fill_pre N @J@ HW HZ ltac:(lia) ltac:(lia)) as HFJ.
  rewrite (fills_snoc Out Off channels_pre fill_pre @J@ HjJ).
  rewrite (set_range_split _ N (Znth @J@ Off 0) channels_pre fill_pre HFJ ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uint_uncarve yb N (sublist 0 (Znth @J@ Off 0) (fills Out (sublist 0 @J@ Off) channels_pre fill_pre))
     (rep fill_pre channels_pre) (sublist (Znth @J@ Off 0 + channels_pre) N (fills Out (sublist 0 @J@ Off) channels_pre fill_pre))
     (Znth @J@ Off 0) channels_pre ltac:(lia) ltac:(lia) ltac:(lia)).
  cancel.'''

# c in 1..3 : the bit tests of the tail
C_CASES = '''
  assert (HcR : 0 <= c < 4) by lia.
'''

PROOFS['entail_wit_1'] = FACTS + '''
  replace (kernel_elements_pre - kernel_elements_pre) with 0 by lia.
  entailer!.
  all: try reflexivity.
  all: try (rewrite fills_sub0; reflexivity).
  all: try (symmetry; apply sublist_self; lia).'''

PROOFS['entail_wit_2'] = FACTS + '''
  assert (HIdx : unpool_idx_ok I kernel_elements_pre) by assumption.
  replace (kernel_elements_pre - kernel_elements) with j by lia.
  replace (kernel_elements_pre - j - (kernel_elements_pre - (j + 1))) with 1 by lia.
  assert (Hj2 : 0 <= j < Zlength Off) by lia.
  pose proof (HW j Hj2) as Hw.
  pose proof (Zlength_fills_win Out Off channels_pre fill_pre N j HW HZ ltac:(lia) ltac:(lia)) as HF.
  entailer!.
  - replace (Znth 0 (sublist j kernel_elements_pre (unpool_tab yb Off)) 0) with (yb + Znth j Off 0 * sizeof_front_end_type FET_uint).
    2: { rewrite <- HK. rewrite Znth_sub_tab by lia. rewrite sizeof_uint. lia. }
    sep_apply (uint_carve yb N (fills Out (sublist 0 j Off) channels_pre fill_pre) (Znth j Off 0) channels_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    cancel.
  - apply tab_snoc_L; lia.
  - apply sublist_sublist_L; lia.
  - rewrite <- HK. apply Znth_sub_tab. lia.'''

PROOFS['entail_wit_3'] = '''
  replace (channels_pre - channels_pre) with 0 by lia.
  entailer!.
  all: first [ reflexivity | lia ].'''

# storeu: four more words of the window
PROOFS['entail_wit_4'] = '''
  rewrite hvx_store_u32_vsplat.
  replace (kernel_elements_pre - kernel_elements) with j_3 by lia.
  replace (channels_pre - c + 32) with (d_2 + 32) by lia.
  sep_apply (uint_full0 (yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint) fill_pre).
  assert (Ho : o = yb + Znth j_3 Off 0 * sizeof_front_end_type FET_uint + d_2 * sizeof_front_end_type FET_uint) by (rewrite sizeof_uint; lia).
  rewrite Ho.
  sep_apply (uint_merge_rep (yb + Znth j_3 Off 0 * sizeof_front_end_type FET_uint) d_2 32 fill_pre ltac:(lia) ltac:(lia)).
  cancel.'''

# back edge of the 32-word loop
PROOFS['entail_wit_5'] = '''
  assert (HK : Zlength Off = kernel_elements_pre) by assumption.
  assert (HX : Zlength X = channels_pre) by assumption.
  assert (HO : Zlength Out = N) by assumption.
  Exists kernel_elements_2.
  rewrite HX, HO, HK.
  replace (kernel_elements_pre - kernel_elements_2) with j_3 by lia.
  entailer!.
  all: try reflexivity.
  all: try rewrite rep_0.
  all: try reflexivity.
  all: try (f_equal; lia).
  all: try (rewrite sizeof_uint; lia).
  all: try (assert (HR : Z.rem d_2 32 = 0) by assumption;
            rewrite (Z.rem_mod_nonneg d_2 32) in HR by lia;
            rewrite (Z.rem_mod_nonneg (channels_pre - (c - 32)) 32) by lia;
            replace (channels_pre - (c - 32)) with (d_2 + 1 * 32) by lia;
            rewrite Z.mod_add by lia; assumption).
  all: try lia.'''

# the 1..31 word tail (vstu with n = 4c bytes) is entered
PROOFS['entail_wit_6'] = '''
  entailer!.
  all: try lia.'''

# the tail was written: the window is complete
PROOFS['entail_wit_8_1'] = FACTS + '''
  assert (Hq : c * sizeof_front_end_type FET_uint ÷ 4 = c) by (rewrite sizeof_uint; apply Z.quot_mul; lia).
  assert (Hv : hvx_vstu_words (c * sizeof_front_end_type FET_uint) (hvx_vsplat fill_pre) = rep fill_pre c).
  { rewrite hvx_vstu_words_vsplat by (rewrite sizeof_uint; lia). rewrite sizeof_uint. rewrite Z.div_mul by lia. reflexivity. }
  rewrite Hq, Hv.
  replace (c - c) with 0 by lia.
  rewrite UIntArray.undef_full_empty.
  replace (kernel_elements_pre - kernel_elements) with j_2 by lia.
  assert (Ho : o = yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint + d * sizeof_front_end_type FET_uint) by (rewrite sizeof_uint; lia).
  rewrite Ho.
  sep_apply (uint_merge_rep (yb + Znth j_2 Off 0 * sizeof_front_end_type FET_uint) d c fill_pre ltac:(lia) ltac:(lia)).
  replace (d + c) with channels_pre by lia.''' + WIN_CLOSE.replace('@J@', 'j_2')

# no tail (c = 0)
PROOFS['entail_wit_8_2'] = FACTS + '''
  assert (Hc : c = 0) by assumption.
  subst c.
  assert (Hd : d = channels_pre) by lia.
  subst d.
  replace (channels_pre - 0) with channels_pre by lia.
  replace (kernel_elements_pre - kernel_elements) with j_2 by lia.
  rewrite UIntArray.undef_full_empty.''' + WIN_CLOSE.replace('@J@', 'j_2')

# outer loop back edge
PROOFS['entail_wit_9'] = '''
  replace (kernel_elements_pre - (kernel_elements - 1)) with (kernel_elements_pre - kernel_elements + 1) by lia.
  entailer!.
  all: try reflexivity.
  replace (kernel_elements_pre - kernel_elements + 1 - 1) with j_2 by lia.
  lia.'''

# last window done: enter the scatter phase
PROOFS['entail_wit_11'] = FACTS + '''
  replace (kernel_elements_pre - kernel_elements + 1) with kernel_elements_pre by lia.
  entailer!.
  all: first
    [ (replace (kernel_elements_pre - (j + 1)) with 0 by lia; apply ptr_full0)
    | (apply sublist_self; lia)
    | (rewrite (sublist_self Off kernel_elements_pre ltac:(lia)); replace (channels_pre - channels_pre) with 0 by lia; rewrite scat_zero_L; reflexivity) ].'''

# ---------------------------------------------------------------- scatter phase (same steps as the RVV unit)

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

PROOFS['entail_wit_13'] = SCAT_FACTS + '''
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

PROOFS['entail_wit_14'] = SCAT_FACTS + '''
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

# back edge of the scatter loop
PROOFS['entail_wit_15'] = '''
  assert (HX : Zlength X = channels_pre) by assumption.
  Exists channels_2.
  rewrite HX.
  entailer!.
  all: try reflexivity.
  all: try lia.'''

PROOFS['return_wit_1'] = '''
  entailer!.
  unfold unpool_ref.
  replace (channels_pre - channels) with channels_pre by lia.
  reflexivity.'''

PROOFS['partial_solve_wit_4_pure'] = '''
  entailer!.
  vc_land2.'''

# the vstu call: 4 <= 4c <= 124, 4c / 4 <= c, 4c % 4 = 0 for 1 <= c < 32
PROOFS['partial_solve_wit_4_pure'] = '''
  entailer!.
  all: vc_vstu.'''
