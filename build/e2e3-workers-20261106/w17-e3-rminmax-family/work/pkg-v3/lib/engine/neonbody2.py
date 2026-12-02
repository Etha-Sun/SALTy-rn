"""Hand-proof templates of the two-chain (rminmax) NEON kernel units: min lanes V0/V1 (init Imin), max lanes W0/W1 (init Imax).
Existential order of the invariants: wit 3,4,7,8,9,10_*: EX W1 W0 V1 V0; wit 5,6: EX W1 V1 W0 V0."""

T_WIT2 = r'''Lemma proof_of_@FN@_entail_wit_2 : @FN@_entail_wit_2.
Proof.
  unfold @FN@_entail_wit_2. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia. try replace (output_pre + 1) with (output_pre + 1) by lia. entailer!.
Qed.
'''
T_WIT3 = r'''Lemma proof_of_@FN@_entail_wit_3 : @FN@_entail_wit_3.
Proof.
  unfold @FN@_entail_wit_3. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia.
  Exists (vgen (fun _ => Imax) 16) (vgen (fun _ => Imax) 16) (vgen (fun _ => Imin) 16) (vgen (fun _ => Imin) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - batch_pre) with 0 by lia.
  all: first [ (apply lane_init_off_min; lia) | (apply lane_init_off_max; lia) ].
Qed.
'''
T_WIT4 = r'''Lemma proof_of_@FN@_entail_wit_4 : @FN@_entail_wit_4.
Proof.
  unfold @FN@_entail_wit_4. right. intros.
  sbst. szn.
  Exists (vgen (fun j => zmax (Znth j W1_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => zmax (Znth j W0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16)
         (vgen (fun j => zmin (Znth j V1_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => zmin (Znth j V0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - (batch - 32)) with ((batch_pre - batch) + 32) by lia.
  all: first [ (apply (lane_step_min 32 Imin A (batch_pre - batch) 0 V0_2); [lia|lia|lia|assumption])
             | (apply (lane_step_min 32 Imin A (batch_pre - batch) 16 V1_2); [lia|lia|lia|assumption])
             | (apply (lane_step_max 32 Imax A (batch_pre - batch) 0 W0_2); [lia|lia|lia|assumption])
             | (apply (lane_step_max 32 Imax A (batch_pre - batch) 16 W1_2); [lia|lia|lia|assumption]) ].
Qed.
'''
T_WIT5 = r'''Lemma proof_of_@FN@_entail_wit_5 : @FN@_entail_wit_5.
Proof.
  unfold @FN@_entail_wit_5. right. intros.
  sbst. szn.
  Exists W1_2 V1_2 (vgen (fun j => zmax (Znth j W0_2 0) (Znth j W1_2 0)) 16) (vgen (fun j => zmin (Znth j V0_2 0) (Znth j V1_2 0)) 16).
  entailer!.
  all: try fin1.
  all: first [ (apply lane_merge_min; assumption) | (apply lane_merge_max; assumption) ].
Qed.
'''
T_WIT6 = r'''Lemma proof_of_@FN@_entail_wit_6 : @FN@_entail_wit_6.
Proof.
  unfold @FN@_entail_wit_6. right. intros.
  sbst. szn.
  Exists W1_2 V1_2 (vgen (fun j => zmax (Znth j W0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16)
                   (vgen (fun j => zmin (Znth j V0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - (batch - 16)) with ((batch_pre - batch) + 16) by lia.
  all: first [ (apply (lane_step_min 16 Imin A (batch_pre - batch) 0 V0_2); [lia|lia|lia|assumption])
             | (apply (lane_step_max 16 Imax A (batch_pre - batch) 0 W0_2); [lia|lia|lia|assumption]) ].
Qed.
'''
T_WIT7 = r'''Lemma proof_of_@FN@_entail_wit_7 : @FN@_entail_wit_7.
Proof.
  unfold @FN@_entail_wit_7. left. intros.
  sbst. szn.
  prop_apply (@ARR@.full_Zlength input_pre batch_pre A). Intros_p HZ.
  pose proof (lane_tree_min Imin A (batch_pre - batch) V0_2 ltac:(assumption) ltac:(lia)) as HT.
  unfold tree16_min in HT.
  pose proof (lane_tree_max Imax A (batch_pre - batch) W0_2 ltac:(assumption) ltac:(lia)) as HT2.
  unfold tree16_max in HT2.
  pose proof (rmin_values_range_@T@ Imin (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : @LST@ A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR.
  pose proof (rmax_values_range_@T@ Imax (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : @LST@ A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR2.
  Exists W1_2 W0_2 V1_2 V0_2.
  entailer!.
  all: try fin1.
Qed.
'''
T_WIT89 = r'''Lemma proof_of_@FN@_entail_wit_@N@ : @FN@_entail_wit_@N@.
Proof.
  unfold @FN@_entail_wit_@N@. right. intros.
  sbst. szn.
  Exists W1_2 W0_2 V1_2 V0_2.
  sep_apply (@ARR@.full_split_to_missing_i input_pre (batch_pre - batch) batch_pre A 0); [|lia].
  szn.
  entailer!.
  all: try fin1.
Qed.
'''
T_WIT10 = r'''Lemma proof_of_@FN@_entail_wit_10_@N@ : @FN@_entail_wit_10_@N@.
Proof.
  unfold @FN@_entail_wit_10_@N@. right. intros.
  sbst. szn.
  Exists W1_2 W0_2 V1_2 V0_2.
  prop_apply (@ARR@.missing_i_Zlength input_pre (batch_pre - batch) 0 batch_pre A); Intros_p HZ.
  sep_apply (merge_cell_@T@ input_pre (batch_pre - batch) batch_pre (Znth (batch_pre - batch) A 0) A); [|lia].
  rewrite replace_Znth_Znth.
  assert (HR : @LO@ <= Znth (batch_pre - batch) A 0 <= @HI@) by (match goal with H : @LST@ A batch_pre |- _ => apply H; lia end).
  try rewrite (@ID@ _ HR) in *.
  replace (batch_pre - (batch - 1)) with ((batch_pre - batch) + 1) by lia.
  try rewrite rmin_values_step in * by lia.
  try rewrite rmax_values_step in * by lia.
  try unfold zmin in *. try unfold zmax in *.
  entailer!.
  all: try fin1.
Qed.
'''
