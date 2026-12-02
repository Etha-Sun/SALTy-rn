(* List-level dataflow of one 8-lane iteration of the AVX kernel (the lists QCP builds, written once as a function),
   its lane-wise unfolding to avx_lane, and the extensionality / append lemmas that tie the stored chunks to sigm_avx. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From SigLanes Require Import LaneBase AvxLanes AvxLists SigmoidLanes SigmSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* vs = 2^n scale: low/high 128 bits shifted separately, then glued by castps128_ps256 / insertf128 (T = the
   undefined upper half returned by _mm256_castps128_ps256) *)
Definition avx_vs (T VN0 : list Z) : list Z :=
  avx_insertf128_hi_list
    (avx_cast128_256_lo_list (avx_castsi128_ps_list (avx_slli128_list (avx_castps_si128_list (avx_cast256_128_list VN0)) 23)) ++ T)
    (avx_castsi128_ps_list (avx_slli128_list (avx_castps_si128_list (avx_extractf128_hi_list VN0)) 23)).

Lemma Znth_avx_vs : forall T VN0 j, 0 <= j < 8 ->
  Znth j (avx_vs T VN0) 0 = bits32 (avx_castsi_ps (avx_slli_epi32 (avx_castps_si (of32 (Znth j VN0 0))) 23)).
Proof.
  intros T VN0 j Hj. unfold avx_vs.
  destruct (Z_lt_dec j 4).
  - rewrite Znth_avx_insertf128_lo by lia.
    rewrite Znth_avx_cast128_256_lo by lia.
    rewrite Znth_avx_castsi128_ps by lia. rewrite Znth_avx_slli128 by lia.
    rewrite Znth_avx_castps_si128 by lia. rewrite Znth_avx_cast256_128 by lia.
    reflexivity.
  - rewrite Znth_avx_insertf128_hi by lia.
    rewrite Znth_avx_castsi128_ps by lia. rewrite Znth_avx_slli128 by lia.
    rewrite Znth_avx_castps_si128 by lia. rewrite Znth_avx_extractf128_hi by lia.
    replace (j - 4 + 4) with j by lia.
    reflexivity.
Qed.

(* the whole per-vector chain of the kernel (u16 / u8 / tail bodies use exactly this dataflow) *)
Definition avx_chain (T X : list Z) : list Z :=
  let VZ := avx_or_list X (avx_set1_list c_sign) in
  let VN0 := avx_add_list (avx_mul_list VZ (avx_set1_list c_log2e)) (avx_set1_list c_magic) in
  let VS := avx_vs T VN0 in
  let VN := avx_sub_list VN0 (avx_set1_list c_magic) in
  let VT1 := avx_add_list (avx_mul_list VN (avx_set1_list c_ln2_hi)) VZ in
  let VT2 := avx_add_list (avx_mul_list VN (avx_set1_list c_ln2_lo)) VT1 in
  let VP1 := avx_add_list (avx_mul_list (avx_set1_list c_c5) VT2) (avx_set1_list c_c4) in
  let VP2 := avx_add_list (avx_mul_list VP1 VT2) (avx_set1_list c_c3) in
  let VP3 := avx_add_list (avx_mul_list VP2 VT2) (avx_set1_list c_c2) in
  let VP4 := avx_add_list (avx_mul_list VP3 VT2) (avx_set1_list c_c1) in
  let VT3 := avx_mul_list VT2 VS in
  let VE := avx_add_list (avx_mul_list VT3 VP4) VS in
  let VD := avx_add_list VE (avx_set1_list c_one) in
  let VF1 := avx_div_list VE VD in
  let VF2 := avx_andnot_list (avx_cmp_lt_os_list VZ (avx_set1_list c_cutoff)) VF1 in
  avx_blendv_list (avx_sub_list (avx_set1_list c_one) VF2) VF2 X.

Lemma Zlength_avx_chain : forall T X, Zlength (avx_chain T X) = 8.
Proof. intros. unfold avx_chain. apply Zlength_avx_blendv_list. Qed.

Lemma Znth_avx_chain : forall T X j, 0 <= j < 8 ->
  Znth j (avx_chain T X) 0 = bits32 (avx_lane (of32 (Znth j X 0))).
Proof.
  intros T X j Hj. unfold avx_chain, avx_lane. cbv zeta.
  repeat (first [ (rewrite Znth_avx_blendv by lia) | (rewrite Znth_avx_sub by lia) | (rewrite Znth_avx_set1 by lia)
                | (rewrite Znth_avx_andnot by lia) | (rewrite Znth_avx_cmp_lt_os by lia)
                | (rewrite Znth_avx_div by lia) | (rewrite Znth_avx_add by lia) | (rewrite Znth_avx_mul by lia)
                | (rewrite Znth_avx_or by lia) | (rewrite Znth_avx_vs by lia) | rewrite of32_bits32 ]).
  reflexivity.
Qed.

(* ---- written chunks ---- *)
Lemma agen_store_ext : forall n (V : list Z) S, 0 <= n -> Zlength S = n ->
  (forall j, 0 <= j < n -> of32 (Znth j V 0) = avx_lane (Znth j S (of32 0))) ->
  agen n (fun j => of32 (Znth j V 0)) = sigm_avx S.
Proof.
  intros n V S Hn HS H. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - unfold sigm_avx. rewrite Zlength_agen by lia. rewrite !Zlength_correct, length_map. rewrite Zlength_correct in HS. lia.
  - intros j Hj. rewrite Zlength_agen in Hj by lia.
    rewrite Znth_agen by lia.
    unfold sigm_avx. unfold Znth at 2. rewrite (nth_indep (map avx_lane S) (of32 0) (avx_lane (of32 0))).
    + rewrite map_nth. change (nth (Z.to_nat j) S (of32 0)) with (Znth j S (of32 0)). apply H; lia.
    + rewrite length_map. rewrite Zlength_correct in HS. lia.
Qed.

Lemma avx_chain_pure : forall (A : list fp32) k r k' (V : list Z),
  0 <= k -> 0 <= r -> k' = k + r -> k' <= Zlength A ->
  (forall j, 0 <= j < r -> of32 (Znth j V 0) = avx_lane (Znth (j + k) A (of32 0))) ->
  sigm_avx (sublist 0 k A) ++ agen r (fun j => of32 (Znth j V 0)) = sigm_avx (sublist 0 k' A).
Proof.
  intros A k r k' V Hk Hr Hk' HA H. subst k'.
  rewrite (sublist_split 0 (k + r) k A) by lia.
  unfold sigm_avx at 2. rewrite map_app. fold (sigm_avx (sublist 0 k A)).
  f_equal. fold (sigm_avx (sublist k (k + r) A)).
  apply agen_store_ext; [lia | rewrite Zlength_sublist; lia |].
  intros j Hj. rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
  apply H; lia.
Qed.

(* ---- the tail ---- *)
Lemma avx_mask_prefix : forall r, 0 <= r <= 7 -> avx_loadu_i256_list avx_mask_table (7 - r) = avx_prefix_mask_list r.
Proof.
  intros r Hr.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst r; vm_compute; reflexivity.
Qed.

(* the three conditional stores of the tail: batch&16 -> storeu128(lo) and continue with hi; batch&8 -> storel_pi and
   movehl; batch&4 -> store_ss.  Together they write exactly the first r lanes (r = batch/4, 1 <= r <= 7). *)
Definition avx_tail_written (VF : list Z) (c4 c2 c1 : bool) : list fp32 :=
  let v1 := if c4 then avx_extractf128_hi_list VF else avx_cast256_128_list VF in
  let v2 := if c2 then avx_movehl_list v1 v1 else v1 in
  (if c4 then avx_storeu128_list (avx_cast256_128_list VF) else nil) ++
  (if c2 then avx_storel_pi_list v1 else nil) ++
  (if c1 then avx_store_ss_list v2 else nil).

Lemma avx_tail_written_correct : forall VF r, Zlength VF = 8 -> 0 <= r <= 7 ->
  avx_tail_written VF (Z.testbit r 2) (Z.testbit r 1) (Z.testbit r 0) = agen r (fun j => of32 (Znth j VF 0)).
Proof.
  intros VF r HV Hr.
  destruct VF as [|a0 [|a1 [|a2 [|a3 [|a4 [|a5 [|a6 [|a7 [|a8 VF]]]]]]]]];
    try (rewrite Zlength_correct in HV; simpl in HV; lia).
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst r;
    unfold avx_tail_written, avx_storeu128_list, avx_storel_pi_list, avx_store_ss_list, avx_movehl_list,
      avx_extractf128_hi_list, avx_cast256_128_list, agen, Znth; simpl; reflexivity.
Qed.
