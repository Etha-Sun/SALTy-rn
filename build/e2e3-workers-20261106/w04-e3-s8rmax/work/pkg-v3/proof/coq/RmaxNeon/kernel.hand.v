Ltac szn := repeat (first [rewrite sizeof_char in * | rewrite Z.quot_1_r in * | rewrite Z.mul_1_r in *]).
Ltac sbst := repeat match goal with H : ?a = _ |- _ => is_var a; subst a end.
Ltac fin1 := first [ reflexivity | lia
  | (rewrite Znth_vgen by lia; first [reflexivity | lia | (f_equal; try f_equal; lia)]) ].

Lemma s8_id : forall x, -128 <= x <= 127 -> signed_last_nbits x 8 = x.
Proof.
  intros x H. apply signed_last_nbits_eq; [lia|].
  replace (2 ^ (8 - 1)) with 128 by reflexivity. lia.
Qed.

Lemma lane_init_off : forall init A m off, 0 < m -> lane_inv init A 0 m off (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [apply Z.mod_0_l; lia|].
  intros j Hj. rewrite Znth_vgen by lia. apply MaxOf_empty. intros i. lia.
Qed.

Lemma merge_char : forall x n m a l, 0 <= n < m ->
  (x + n) # Char |-> a ** CharArray.missing_i x n 0 m l |-- CharArray.full x m (replace_Znth n a l).
Proof.
  intros. pose proof (CharArray.missing_i_merge_to_full x n m a l H) as M. cbv beta in M.
  rewrite sizeof_char, Z.mul_1_r in M. exact M.
Qed.

Lemma lane_inv_ranges : forall init A pos m off V n, lane_inv init A pos m off V ->
  -128 <= init <= 127 -> int8_list A n -> pos <= n -> forall j, 0 <= j < 16 -> -128 <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V n H Hi HA Hp j Hj. eapply lane_inv_range; [exact H | exact Hi | | exact Hj].
  intros i Hi'. apply HA. lia.
Qed.

Ltac vrng V :=
  match goal with
  | H : lane_inv ?i ?A ?p ?m ?o V, HA : int8_list ?A ?n |- _ =>
    let HR := fresh "HVr" in
    pose proof (lane_inv_ranges i A p m o V n H ltac:(lia) HA ltac:(lia)) as HR;
    pose proof (HR 0 ltac:(lia)); pose proof (HR 1 ltac:(lia)); pose proof (HR 2 ltac:(lia)); pose proof (HR 3 ltac:(lia));
    pose proof (HR 4 ltac:(lia)); pose proof (HR 5 ltac:(lia)); pose proof (HR 6 ltac:(lia)); pose proof (HR 7 ltac:(lia));
    pose proof (HR 8 ltac:(lia)); pose proof (HR 9 ltac:(lia)); pose proof (HR 10 ltac:(lia)); pose proof (HR 11 ltac:(lia));
    pose proof (HR 12 ltac:(lia)); pose proof (HR 13 ltac:(lia)); pose proof (HR 14 ltac:(lia)); pose proof (HR 15 ltac:(lia));
    clear HR
  end.

Lemma lane_of_pack : forall w m0 m1 m2 m3 m4 m5 m6 m7, w = pack8 m0 m1 m2 m3 m4 m5 m6 m7 ->
  (-128 <= m0 <= 127 /\ -128 <= m1 <= 127 /\ -128 <= m2 <= 127 /\ -128 <= m3 <= 127 /\
   -128 <= m4 <= 127 /\ -128 <= m5 <= 127 /\ -128 <= m6 <= 127 /\ -128 <= m7 <= 127) ->
  lane8 w 0 = m0 /\ lane8 w 1 = m1 /\ lane8 w 2 = m2 /\ lane8 w 3 = m3 /\
  lane8 w 4 = m4 /\ lane8 w 5 = m5 /\ lane8 w 6 = m6 /\ lane8 w 7 = m7.
Proof.
  intros w m0 m1 m2 m3 m4 m5 m6 m7 -> (H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7).
  apply lane8_pack8; assumption.
Qed.

Ltac rngs := repeat split; unfold zmax;
  repeat match goal with |- context[lane8 ?w ?k] =>
    let H := fresh "R" in pose proof (lane8_range w k) as H; generalize dependent (lane8 w k) end;
  intros; lia.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_1 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_1.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_1. left. intros.
  prop_apply (full_all_range input_pre batch_pre A). Intros_p HI.
  rewrite sizeof_char. entailer!. first [apply Z.mod_1_r | apply Z.rem_1_r | lia].
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_2 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_2.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_2. right. intros.
  szn. replace (output_pre + 0) with output_pre by lia. entailer!.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_3 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_3.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_3. right. intros.
  szn. try replace (output_pre + 0) with output_pre by lia.
  Exists (vgen (fun _ => Init) 16) (vgen (fun _ => Init) 16).
  entailer!.
  all: try fin1.
  all: (replace (batch_pre - batch_pre) with 0 by lia; apply lane_init_off; lia).
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_4 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_4.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_4. right. intros.
  sbst. szn.
  Exists (vgen (fun j => zmax (Znth j V1_2 0) (Znth (batch_pre - batch + 16 + j) A 0)) 16)
         (vgen (fun j => zmax (Znth j V0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  all: replace (batch_pre - (batch - 32)) with ((batch_pre - batch) + 32) by lia.
  all: first [ (apply (lane_step 32 Init A (batch_pre - batch) 0 V0_2); [lia|lia|lia|assumption])
             | (apply (lane_step 32 Init A (batch_pre - batch) 16 V1_2); [lia|lia|lia|assumption]) ].
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_5 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_5.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_5. right. intros.
  sbst. szn.
  Exists V1_2 (vgen (fun j => zmax (Znth j V0_2 0) (Znth j V1_2 0)) 16).
  entailer!.
  all: try fin1.
  apply lane_merge; assumption.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_6 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_6.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_6. right. intros.
  sbst. szn.
  Exists V1_2 (vgen (fun j => zmax (Znth j V0_2 0) (Znth (batch_pre - batch + 0 + j) A 0)) 16).
  entailer!.
  all: try fin1.
  replace (batch_pre - (batch - 16)) with ((batch_pre - batch) + 16) by lia.
  apply (lane_step 16 Init A (batch_pre - batch) 0 V0_2); [lia|lia|lia|assumption].
Qed.


Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_7 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_7.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_7. left. intros.
  sbst. szn.
  prop_apply (CharArray.full_Zlength input_pre batch_pre A). Intros_p HZ.
  pose proof (lane_tree Init A (batch_pre - batch) V0_2 ltac:(assumption) ltac:(lia)) as HT.
  unfold tree16 in HT.
  pose proof (rmax_values_range Init (batch_pre - batch) A ltac:(lia) ltac:(lia)
    ltac:(match goal with H : int8_list A batch_pre |- _ => intros i Hi; apply H; lia end)) as HR.
  Exists V1_2 V0_2.
  entailer!.
  all: try fin1.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_8 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_8.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_8. right. intros.
  sbst. szn.
  Exists V1_2 V0_2.
  sep_apply (CharArray.full_split_to_missing_i input_pre (batch_pre - batch) batch_pre A 0); [|lia].
  szn.
  entailer!.
  all: try fin1.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_9 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_9.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_9. right. intros.
  sbst. szn.
  Exists V1_2 V0_2.
  sep_apply (CharArray.full_split_to_missing_i input_pre (batch_pre - batch) batch_pre A 0); [|lia].
  szn.
  entailer!.
  all: try fin1.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_1 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_1.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_1. right. intros.
  sbst. szn.
  Exists V1_2 V0_2.
  prop_apply (CharArray.missing_i_Zlength input_pre (batch_pre - batch) 0 batch_pre A); Intros_p HZ.
  sep_apply (merge_char input_pre (batch_pre - batch) batch_pre (Znth (batch_pre - batch) A 0) A); [|lia].
  rewrite replace_Znth_Znth.
  assert (HR : -128 <= Znth (batch_pre - batch) A 0 <= 127) by (match goal with H : int8_list A batch_pre |- _ => apply H; lia end).
  try rewrite (s8_id _ HR) in *.
  replace (batch_pre - (batch - 1)) with ((batch_pre - batch) + 1) by lia.
  try rewrite rmax_values_step in * by lia.
  unfold zmax in *.
  entailer!.
  all: try fin1.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_2 : xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_2.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_entail_wit_10_2. right. intros.
  sbst. szn.
  Exists V1_2 V0_2.
  prop_apply (CharArray.missing_i_Zlength input_pre (batch_pre - batch) 0 batch_pre A); Intros_p HZ.
  sep_apply (merge_char input_pre (batch_pre - batch) batch_pre (Znth (batch_pre - batch) A 0) A); [|lia].
  rewrite replace_Znth_Znth.
  assert (HR : -128 <= Znth (batch_pre - batch) A 0 <= 127) by (match goal with H : int8_list A batch_pre |- _ => apply H; lia end).
  try rewrite (s8_id _ HR) in *.
  replace (batch_pre - (batch - 1)) with ((batch_pre - batch) + 1) by lia.
  try rewrite rmax_values_step in * by lia.
  unfold zmax in *.
  entailer!.
  all: try fin1.
Qed.

Lemma proof_of_xnn_reduce_max_s8_return_wit_1 : xnn_reduce_max_s8_return_wit_1.
Proof.
  unfold xnn_reduce_max_s8_return_wit_1. right. intros.
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH7 ltac:(rngs)) as (p20 & p21 & p22 & p23 & p24 & p25 & p26 & p27).
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH6 ltac:(rngs)) as (p30 & p31 & p32 & p33 & p34 & p35 & p36 & p37).
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH5 ltac:(rngs)) as (p40 & p41 & p42 & p43 & p44 & p45 & p46 & p47).
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH4 ltac:(rngs)) as (p50 & p51 & p52 & p53 & p54 & p55 & p56 & p57).
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH3 ltac:(rngs)) as (p60 & p61 & p62 & p63 & p64 & p65 & p66 & p67).
  destruct (lane_of_pack _ _ _ _ _ _ _ _ _ PreH2 ltac:(rngs)) as (p70 & p71 & p72 & p73 & p74 & p75 & p76 & p77).
  rewrite PreH1, p70, p60, p61, p50, p51, p52, p53, p40, p41, p42, p43, p44, p45, p46, p47,
    p20, p21, p22, p23, p24, p25, p26, p27, p30, p31, p32, p33, p34, p35, p36, p37.
  entailer!.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23_pure : xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23_pure.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23_pure. left. intros.
  sbst. szn. vrng V0.
  entailer!. all: try lia.
Qed.

Lemma proof_of_xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23 : xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23.
Proof.
  unfold xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23, xnn_s8_rmax_ukernel__neon_u32_acc2_partial_solve_wit_23_aux.
  intros _. intros. sbst. szn. vrng V0.
  try (unfold UndefStructPredint8x16_t; csimpl).
  entailer!. all: try lia.
Qed.
