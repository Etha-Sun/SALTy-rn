(* Pure lemmas used by the verification conditions of the AVX2 unit: one loop step extends the verified output prefix (av_pref)
   by the bytes the kernel stores.  They reduce to the proven per-block models of proof/bridge (avx_store16, avx_store8, avx_tail_ok). *)
Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Import LaneBase LaneLemmas AvxLists ElemBridge AvxBlocks AvxBlocks16 AvxTail AvxKernel AvxRun AvxKernelDefs AvxTailParts.
Import ListNotations.
Open Scope Z_scope.

Lemma sub_hi8 : forall (i : Z) (A : list Z), 0 <= i -> sublist i (i + 8) A = firstn 8 (sublist i (i + 16) A).
Proof.
  intros i A Hi. unfold sublist.
  replace (Z.to_nat (i + 8)) with (Z.to_nat i + 8)%nat by lia.
  replace (Z.to_nat (i + 16)) with (Z.to_nat i + 16)%nat by lia.
  rewrite firstn_skipn_comm, firstn_firstn.
  replace (Nat.min (Z.to_nat i + 8) (Z.to_nat i + 16)) with (Z.to_nat i + 8)%nat by lia.
  reflexivity.
Qed.

Lemma sub_lo8 : forall (i : Z) (A : list Z), 0 <= i -> sublist (i + 8) (i + 8 + 8) A = skipn 8 (sublist i (i + 16) A).
Proof.
  intros i A Hi. unfold sublist.
  replace (Z.to_nat (i + 8 + 8)) with (Z.to_nat i + 16)%nat by lia.
  replace (Z.to_nat (i + 16)) with (Z.to_nat i + 16)%nat by lia.
  rewrite skipn_skipn. replace (8 + Z.to_nat i)%nat with (Z.to_nat (i + 8)) by lia. reflexivity.
Qed.

Lemma loadl_first : forall l, avx_loadl_epi64 (firstn 8 l) = avx_loadl_epi64 l.
Proof. intros l. unfold avx_loadl_epi64. rewrite firstn_firstn. replace (Nat.min 8 8) with 8%nat by reflexivity. reflexivity. Qed.

Lemma vacc8_first : forall p a b, avx_vacc8 p (firstn 8 a) (firstn 8 b) = avx_vacc8 p a b.
Proof. intros. unfold avx_vacc8. rewrite !loadl_first. reflexivity. Qed.

Lemma av_out16_eq : forall bias am bm sh ozp omin omax A B i j, 0 <= i -> j = i + 8 ->
  av_out16 bias am bm sh ozp omin omax A B i j
  = avx_block16 (av_params bias am bm sh ozp omin omax) (sublist i (i + 16) A) (sublist i (i + 16) B).
Proof.
  intros bias am bm sh ozp omin omax A B i j Hi Hj. subst j.
  unfold av_out16, avx_block16. cbv zeta.
  rewrite (sub_hi8 i A Hi), (sub_hi8 i B Hi), !vacc8_first.
  rewrite <- (sub_lo8 i A Hi), <- (sub_lo8 i B Hi). reflexivity.
Qed.

Lemma av_out8_eq : forall bias am bm sh ozp omin omax A B i,
  av_out8 bias am bm sh ozp omin omax A B i
  = avx_block8 (av_params bias am bm sh ozp omin omax) (sublist i (i + 8) A) (sublist i (i + 8) B).
Proof. reflexivity. Qed.

Lemma rng_forall : forall l, (forall i, 0 <= i < Zlength l -> -128 <= Znth i l 0 <= 127) -> Forall i8 l.
Proof.
  intros l H. apply Forall_forall. intros x Hx.
  destruct (In_nth l x 0 Hx) as (n & Hn & E).
  specialize (H (Z.of_nat n)). rewrite Zlength_correct in H.
  assert (Hr : 0 <= Z.of_nat n < Z.of_nat (length l)) by lia.
  specialize (H Hr). unfold Znth in H. rewrite Nat2Z.id in H. rewrite E in H. unfold i8. exact H.
Qed.

Lemma params_ok : forall bias am bm sh ozp omin omax,
  0 <= sh <= 31 -> -32768 <= ozp <= 32767 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  avx_params_ok (av_params bias am bm sh ozp omin omax).
Proof.
  intros. unfold avx_params_ok, av_params, i8. simpl.
  change (2 ^ 15) with 32768. repeat split; lia.
Qed.

Lemma av_vadd_len : forall bias am bm sh ozp omin omax A B,
  Zlength (av_vadd bias am bm sh ozp omin omax A B) = Z.min (Zlength A) (Zlength B).
Proof.
  intros. unfold av_vadd. rewrite !Zlength_correct, length_map2. lia.
Qed.

Lemma av_pref_ext : forall bias am bm sh ozp omin omax A B k L X n,
  0 <= k -> 0 <= n ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  X = firstn (Z.to_nat n) (skipn (Z.to_nat k) (av_vadd bias am bm sh ozp omin omax A B)) ->
  av_pref bias am bm sh ozp omin omax A B (k + n) (L ++ X).
Proof.
  intros bias am bm sh ozp omin omax A B k L X n Hk Hn H HX.
  unfold av_pref in *. rewrite H, HX. rewrite Z2Nat.inj_add by lia. rewrite firstn_split. reflexivity.
Qed.

Lemma av_slice : forall bias am bm sh ozp omin omax A B k n, 0 <= k -> 0 <= n ->
  firstn (Z.to_nat n) (skipn (Z.to_nat k) (av_vadd bias am bm sh ozp omin omax A B))
  = map2 (avx_lane (av_params bias am bm sh ozp omin omax))
         (firstn (Z.to_nat n) (sublist k (k + n) A)) (firstn (Z.to_nat n) (sublist k (k + n) B)).
Proof.
  intros bias am bm sh ozp omin omax A B k n Hk Hn. unfold av_vadd.
  assert (E : forall l : list Z, firstn (Z.to_nat n) (sublist k (k + n) l) = firstn (Z.to_nat n) (skipn (Z.to_nat k) l)).
  { intros l. unfold sublist. replace (Z.to_nat (k + n)) with (Z.to_nat k + Z.to_nat n)%nat by lia.
    rewrite !firstn_skipn_comm, firstn_firstn.
    replace (Nat.min (Z.to_nat k + Z.to_nat n) (Z.to_nat k + Z.to_nat n)) with (Z.to_nat k + Z.to_nat n)%nat by lia.
    reflexivity. }
  rewrite !E. rewrite map2_firstn, map2_skipn. reflexivity.
Qed.

Section Pref16.
Variables bias am bm sh ozp omin omax : Z.
Variables A B : list Z.
Variable kk : Z.
Hypothesis HzA : Zlength A = 8 * kk.
Hypothesis HzB : Zlength B = 8 * kk.
Hypothesis HrA : forall i, 0 <= i < 8 * kk -> -128 <= Znth i A 0 <= 127.
Hypothesis HrB : forall i, 0 <= i < 8 * kk -> -128 <= Znth i B 0 <= 127.
Hypothesis Hsh : 0 <= sh <= 31.
Hypothesis Hoz : -32768 <= ozp <= 32767.
Hypothesis Hmin : -128 <= omin <= 127.
Hypothesis Hmax : -128 <= omax <= 127.

Lemma sub_len : forall (l : list Z) i n, 0 <= i -> 0 <= n -> i + n <= Zlength l -> length (sublist i (i + n) l) = Z.to_nat n.
Proof. intros. rewrite sublist_length by lia. f_equal. lia. Qed.

Lemma FA : Forall i8 A.
Proof. apply rng_forall. intros i Hi. rewrite HzA in Hi. apply HrA. exact Hi. Qed.
Lemma FB : Forall i8 B.
Proof. apply rng_forall. intros i Hi. rewrite HzB in Hi. apply HrB. exact Hi. Qed.

Lemma sub_forall16 : forall (l : list Z) k, Forall i8 l -> Forall i8 (firstn 16 (sublist k (k + 16) l)).
Proof. intros. apply Forall_firstn. unfold sublist. apply Forall_skipn. apply Forall_firstn. assumption. Qed.

Lemma sub_forall8 : forall (l : list Z) k, Forall i8 l -> Forall i8 (firstn 8 (sublist k (k + 8) l)).
Proof. intros. apply Forall_firstn. unfold sublist. apply Forall_skipn. apply Forall_firstn. assumption. Qed.

Lemma pref16 : forall k L i j,
  0 <= k -> k + 16 <= 8 * kk -> i = k -> j = k + 8 ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + 16)
    (L ++ avx_storeu_si128 (av_out16 bias am bm sh ozp omin omax A B i j)).
Proof.
  intros k L i j Hk Hlen Hi Hj H. subst i j.
  apply av_pref_ext; [ lia | lia | exact H | ].
  rewrite av_out16_eq by lia.
  rewrite avx_store16.
  - rewrite av_slice by lia. reflexivity.
  - apply params_ok; assumption.
  - rewrite sub_len by lia. lia.
  - rewrite sub_len by lia. lia.
  - apply sub_forall16. apply FA.
  - apply sub_forall16. apply FB.
Qed.

Lemma pref8 : forall k L i,
  0 <= k -> k + 8 <= 8 * kk -> i = k ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + 8) (L ++ avx_storel_epi64 (av_out8 bias am bm sh ozp omin omax A B i)).
Proof.
  intros k L i Hk Hlen Hi H. subst i.
  apply av_pref_ext; [ lia | lia | exact H | ].
  unfold av_out8.
  rewrite avx_store8.
  - rewrite av_slice by lia. reflexivity.
  - apply params_ok; assumption.
  - rewrite sub_len by lia. lia.
  - rewrite sub_len by lia. lia.
  - apply sub_forall8. apply FA.
  - apply sub_forall8. apply FB.
Qed.
Lemma pref16x : forall k L i j X,
  0 <= k -> k + 16 <= 8 * kk -> i = k -> j = k + 8 -> X = av_out16 bias am bm sh ozp omin omax A B i j ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + 16) (L ++ avx_storeu_si128 X).
Proof. intros. subst X. apply pref16; assumption. Qed.

Lemma pref8x : forall k L i X,
  0 <= k -> k + 8 <= 8 * kk -> i = k -> X = av_out8 bias am bm sh ozp omin omax A B i ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + 8) (L ++ avx_storel_epi64 X).
Proof. intros. subst X. apply pref8; assumption. Qed.
End Pref16.

Lemma land_cases7 : forall b, 0 <= b <= 7 ->
  0 <= Z.land b 4 <= 4 /\ 0 <= Z.land b 6 <= 6 /\ Z.land b 6 = Z.land b 4 + Z.land b 2 /\
  0 <= Z.land b 2 <= 2 /\ 0 <= Z.land b 1 <= 1 /\ b = Z.land b 6 + Z.land b 1 /\
  (Z.land b 4 = 0 \/ Z.land b 4 = 4) /\ (Z.land b 2 = 0 \/ Z.land b 2 = 2) /\ (Z.land b 1 = 0 \/ Z.land b 1 = 1).
Proof.
  intros b H. assert (b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst; vm_compute; repeat split; first [ lia | (left; reflexivity) | (right; reflexivity) | (intro; discriminate) ].
Qed.

Section TailS.
Variables bias am bm sh ozp omin omax : Z.
Variables A B : list Z.
Variable kk : Z.
Hypothesis HzA : Zlength A = 8 * kk.
Hypothesis HzB : Zlength B = 8 * kk.
Hypothesis HrA : forall i, 0 <= i < 8 * kk -> -128 <= Znth i A 0 <= 127.
Hypothesis HrB : forall i, 0 <= i < 8 * kk -> -128 <= Znth i B 0 <= 127.
Hypothesis Hsh : 0 <= sh <= 31.
Hypothesis Hoz : -32768 <= ozp <= 32767.
Hypothesis Hmin : -128 <= omin <= 127.
Hypothesis Hmax : -128 <= omax <= 127.

Lemma tail_bytes3 : forall k b, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 ->
  let V := av_out8 bias am bm sh ozp omin omax A B k in
  let M := firstn 8 (skipn (Z.to_nat k) (av_vadd bias am bm sh ozp omin omax A B)) in
  av_o1 V b = firstn (Z.to_nat (Z.land b 4)) M /\
  av_o1 V b ++ av_o2 V b = firstn (Z.to_nat (Z.land b 6)) M /\
  av_o1 V b ++ av_o2 V b ++ av_o3 V b = firstn (Z.to_nat b) M.
Proof.
  intros k b Hk Hlen Hb V M. unfold V, M.
  assert (HM : firstn 8 (skipn (Z.to_nat k) (av_vadd bias am bm sh ozp omin omax A B))
    = map2 (avx_lane (av_params bias am bm sh ozp omin omax)) (firstn 8 (sublist k (k + 8) A)) (firstn 8 (sublist k (k + 8) B))).
  { change 8%nat with (Z.to_nat 8). rewrite av_slice by lia. reflexivity. }
  rewrite HM. unfold av_out8.
  assert (F8A : Forall i8 (firstn 8 (sublist k (k + 8) A))) by (apply sub_forall8; apply (FA A kk HzA HrA)).
  assert (F8B : Forall i8 (firstn 8 (sublist k (k + 8) B))) by (apply sub_forall8; apply (FB B kk HzB HrB)).
  assert (LA : length (sublist k (k + 8) A) = 8%nat) by (rewrite sub_len by lia; reflexivity).
  assert (LB : length (sublist k (k + 8) B) = 8%nat) by (rewrite sub_len by lia; reflexivity).
  pose proof (avx_block8_bytes (av_params bias am bm sh ozp omin omax) (sublist k (k + 8) A) (sublist k (k + 8) B) (params_ok _ _ _ _ _ _ _ Hsh Hoz Hmin Hmax)
    ltac:(lia) ltac:(lia) F8A F8B) as BB.
  destruct (avx_block8_shape (av_params bias am bm sh ozp omin omax) (sublist k (k + 8) A) (sublist k (k + 8) B) (params_ok _ _ _ _ _ _ _ Hsh Hoz Hmin Hmax)
    ltac:(lia) ltac:(lia) F8A F8B) as (N & HN & IN & E).
  destruct (words16_shape N HN IN) as (w0&w1&w2&w3&EW&R0&R1&R2&R3).
  rewrite E, EW in BB |- *.
  destruct (tail_parts_w w0 w1 w2 w3 b R0 R1 R2 R3 Hb) as (T1&T2&T3).
  rewrite BB in T1, T2, T3.
  assert (HL : length (map2 (avx_lane (av_params bias am bm sh ozp omin omax)) (firstn 8 (sublist k (k + 8) A)) (firstn 8 (sublist k (k + 8) B))) = 8%nat)
    by (rewrite length_map2, !length_firstn; lia).
  assert (FM : forall n, (n <= 8)%nat -> firstn n (map2 (avx_lane (av_params bias am bm sh ozp omin omax)) (firstn 8 (sublist k (k + 8) A)) (firstn 8 (sublist k (k + 8) B))
    ++ map2 (avx_lane (av_params bias am bm sh ozp omin omax)) (firstn 8 (sublist k (k + 8) A)) (firstn 8 (sublist k (k + 8) B)))
    = firstn n (map2 (avx_lane (av_params bias am bm sh ozp omin omax)) (firstn 8 (sublist k (k + 8) A)) (firstn 8 (sublist k (k + 8) B)))).
  { intros n Hn. rewrite firstn_app, HL. replace (n - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    rewrite (firstn_all2 (n := 8%nat)) by lia. reflexivity. }
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & _).
  rewrite FM in T1, T2, T3 by lia.
  repeat split; assumption.
Qed.

Lemma pref_step_gen : forall (V0 : list Z) k m n L X K1 K2, 0 <= k -> 0 <= m -> m <= n -> K1 = k + m -> K2 = k + n ->
  L = firstn (Z.to_nat K1) V0 ->
  firstn (Z.to_nat m) (firstn 8 (skipn (Z.to_nat k) V0)) ++ X = firstn (Z.to_nat n) (firstn 8 (skipn (Z.to_nat k) V0)) ->
  n <= 8 ->
  L ++ X = firstn (Z.to_nat K2) V0.
Proof.
  intros V0 k m n L X K1 K2 Hk Hm Hmn H1 H2 HL HX Hn. subst K1 K2.
  rewrite !firstn_firstn in HX.
  replace (Nat.min (Z.to_nat m) 8) with (Z.to_nat m) in HX by lia.
  replace (Nat.min (Z.to_nat n) 8) with (Z.to_nat n) in HX by lia.
  rewrite HL. rewrite !Z2Nat.inj_add by lia. rewrite !firstn_split.
  rewrite <- app_assoc, HX. reflexivity.
Qed.

Lemma o1_t : forall V b, Z.land b 4 <> 0 -> av_o1 V b = avx_storeu_si32 V.
Proof. intros V b H. unfold av_o1. destruct (Z.eqb (Z.land b 4) 0) eqn:E; [ apply Z.eqb_eq in E; congruence | reflexivity ]. Qed.
Lemma o1_f : forall V b, Z.land b 4 = 0 -> av_o1 V b = [].
Proof. intros V b H. unfold av_o1. rewrite H. reflexivity. Qed.
Lemma o2_t : forall V b, Z.land b 2 <> 0 -> av_o2 V b = avx_storeu_si16 (av_tv4 V b).
Proof. intros V b H. unfold av_o2. destruct (Z.eqb (Z.land b 2) 0) eqn:E; [ apply Z.eqb_eq in E; congruence | reflexivity ]. Qed.
Lemma o2_f : forall V b, Z.land b 2 = 0 -> av_o2 V b = [].
Proof. intros V b H. unfold av_o2. rewrite H. reflexivity. Qed.
Lemma o3_t : forall V b, Z.land b 1 <> 0 -> av_o3 V b = [sgn 8 (avx_extract_epi8 (av_tv V b) 0)].
Proof. intros V b H. unfold av_o3. destruct (Z.eqb (Z.land b 1) 0) eqn:E; [ apply Z.eqb_eq in E; congruence | reflexivity ]. Qed.
Lemma o3_f : forall V b, Z.land b 1 = 0 -> av_o3 V b = [].
Proof. intros V b H. unfold av_o3. rewrite H. reflexivity. Qed.
Lemma tv4_t : forall V b, Z.land b 4 <> 0 -> av_tv4 V b = avx_srli_epi64 V 32.
Proof. intros V b H. unfold av_tv4. destruct (Z.eqb (Z.land b 4) 0) eqn:E; [ apply Z.eqb_eq in E; congruence | reflexivity ]. Qed.
Lemma tv4_f : forall V b, Z.land b 4 = 0 -> av_tv4 V b = V.
Proof. intros V b H. unfold av_tv4. rewrite H. reflexivity. Qed.
Lemma tv_t : forall V b, Z.land b 2 <> 0 -> av_tv V b = avx_srli_epi32 (av_tv4 V b) 16.
Proof. intros V b H. unfold av_tv. cbv zeta. destruct (Z.eqb (Z.land b 2) 0) eqn:E; [ apply Z.eqb_eq in E; congruence | reflexivity ]. Qed.
Lemma tv_f : forall V b, Z.land b 2 = 0 -> av_tv V b = av_tv4 V b.
Proof. intros V b H. unfold av_tv. cbv zeta. rewrite H. reflexivity. Qed.

Lemma pref_o1 : forall k b L, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + Z.land b 4) (L ++ av_o1 (av_out8 bias am bm sh ozp omin omax A B k) b).
Proof.
  intros k b L Hk Hl Hb H.
  destruct (tail_bytes3 k b Hk Hl Hb) as (T1 & T2 & T3).
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & LC4 & LC5 & LC6 & _).
  unfold av_pref in *. eapply (pref_step_gen _ k 0 (Z.land b 4) L _ k _); [ lia | lia | lia | lia | reflexivity | exact H | | lia ].
  simpl. rewrite T1. reflexivity.
Qed.

Lemma pref_o2 : forall k b L, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 ->
  av_pref bias am bm sh ozp omin omax A B (k + Z.land b 4) L ->
  av_pref bias am bm sh ozp omin omax A B (k + Z.land b 6) (L ++ av_o2 (av_out8 bias am bm sh ozp omin omax A B k) b).
Proof.
  intros k b L Hk Hl Hb H.
  destruct (tail_bytes3 k b Hk Hl Hb) as (T1 & T2 & T3).
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & LC4 & LC5 & LC6 & _).
  unfold av_pref in *. eapply (pref_step_gen _ k (Z.land b 4) (Z.land b 6) L _ (k + Z.land b 4) _); [ lia | lia | lia | reflexivity | reflexivity | exact H | | lia ].
  rewrite <- T1. exact T2.
Qed.

Lemma pref_o3 : forall k b L, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 ->
  av_pref bias am bm sh ozp omin omax A B (k + Z.land b 6) L ->
  av_pref bias am bm sh ozp omin omax A B (k + b) (L ++ av_o3 (av_out8 bias am bm sh ozp omin omax A B k) b).
Proof.
  intros k b L Hk Hl Hb H.
  destruct (tail_bytes3 k b Hk Hl Hb) as (T1 & T2 & T3).
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & LC4 & LC5 & LC6 & _).
  unfold av_pref in *. eapply (pref_step_gen _ k (Z.land b 6) b L _ (k + Z.land b 6) _); [ lia | lia | lia | reflexivity | reflexivity | exact H | | lia ].
  rewrite <- T2. rewrite <- app_assoc. exact T3.
Qed.

Lemma pref_last : forall k b L K K', 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 -> Z.land b 1 = 1 ->
  av_pref bias am bm sh ozp omin omax A B K' L -> K = k + b -> K' = k + Z.land b 6 ->
  av_pref bias am bm sh ozp omin omax A B K (L ++ [sgn 8 (avx_extract_epi8 (av_tv (av_out8 bias am bm sh ozp omin omax A B k) b) 0)]).
Proof.
  intros k b L K K' Hk Hl Hb F H HK HK'. subst K K'.
  pose proof (pref_o3 k b L Hk Hl Hb H) as P.
  rewrite o3_t in P by lia. exact P.
Qed.

Lemma pref4 : forall k b L, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 -> Z.land b 4 = 4 ->
  av_pref bias am bm sh ozp omin omax A B k L ->
  av_pref bias am bm sh ozp omin omax A B (k + 4) (L ++ avx_storeu_si32 (av_out8 bias am bm sh ozp omin omax A B k)).
Proof.
  intros k b L Hk Hl Hb F H. pose proof (pref_o1 k b L Hk Hl Hb H) as P.
  rewrite F in P. rewrite o1_t in P by lia. exact P.
Qed.

Lemma pref2 : forall k b L c W, 0 <= k -> k + 8 <= 8 * kk -> 1 <= b <= 7 -> c = Z.land b 4 -> Z.land b 2 = 2 ->
  W = av_tv4 (av_out8 bias am bm sh ozp omin omax A B k) b ->
  av_pref bias am bm sh ozp omin omax A B (k + c) L ->
  av_pref bias am bm sh ozp omin omax A B (k + c + 2) (L ++ avx_storeu_si16 W).
Proof.
  intros k b L c W Hk Hl Hb Hc F HW H. subst c W. pose proof (pref_o2 k b L Hk Hl Hb H) as P.
  destruct (land_cases7 b ltac:(lia)) as (LC1 & LC2 & LC3 & _).
  rewrite LC3, F in P. rewrite o2_t in P by lia. rewrite <- Z.add_assoc. exact P.
Qed.
End TailS.

Lemma pref_final : forall bias am bm sh ozp omin omax A B n L, 0 <= n ->
  av_pref bias am bm sh ozp omin omax A B n L ->
  L = av_vadd bias am bm sh ozp omin omax (sublist 0 n A) (sublist 0 n B).
Proof.
  intros bias am bm sh ozp omin omax A B n L Hn H.
  unfold av_pref in H. rewrite H. unfold av_vadd.
  rewrite <- map2_firstn.
  assert (E : forall l : list Z, sublist 0 n l = firstn (Z.to_nat n) l).
  { intros l. unfold sublist. simpl. reflexivity. }
  rewrite !E.
  reflexivity.
Qed.
