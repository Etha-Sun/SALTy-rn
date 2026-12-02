(* Loop / tail array lemmas for the x86 AVX vsigmoid kernel proofs (separation-logic side of the chunked stores). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From SigLanes Require Import LaneBase AvxLanes AvxLists SigmoidLanes SigmSpec AvxChain Chain.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma chain_lane_ok : forall T X (S : list fp32) j, 0 <= j < 8 ->
  Znth j X 0 = bits32 (Znth j S (of32 0)) ->
  of32 (Znth j (avx_chain T X) 0) = avx_lane (Znth j S (of32 0)).
Proof.
  intros T X S j Hj H. rewrite Znth_avx_chain by lia. rewrite of32_bits32. rewrite H. rewrite of32_bits32. reflexivity.
Qed.

Lemma chunk_store_u : forall T (S : list fp32), Zlength S = 8 ->
  avx_storeu256_list (avx_chain T (avx_loadu256_list S)) = sigm_avx S.
Proof.
  intros T S HS. unfold avx_storeu256_list.
  apply (agen_store_ext 8 _ S); [lia | exact HS | ].
  intros j Hj. apply chain_lane_ok; [lia | ]. apply Znth_avx_loadu256; lia.
Qed.

Lemma am64 : Arch64.addr_max_unsigned = 18446744073709551615.
Proof. vm_compute. reflexivity. Qed.

Lemma am64' : addr_max_unsigned = 18446744073709551615.
Proof. vm_compute. reflexivity. Qed.

Lemma mt_valid_at : forall x l i, 0 <= i < 14 ->
  IntArray.full x 14 l |-- “ x + i * sizeof(INT) >= 0 /\ x + i * sizeof(INT) + 3 <= addr_max_unsigned ”.
Proof.
  intros x l i Hi.
  sep_apply (IntArray.full_split_to_missing_i x i 14 l 0); [ | lia ].
  unfold StoreIntAsElement.storeA.
  prop_apply valid_store_int.
  Intros.
  unfold isvalidptr_int in H0.
  entailer!.
Qed.

Lemma sigm_split : forall (A : list fp32) k m, 0 <= k -> k <= m -> m <= Zlength A ->
  sigm_avx (sublist 0 k A) ++ sigm_avx (sublist k m A) = sigm_avx (sublist 0 m A).
Proof.
  intros A k m Hk Hkm Hm. unfold sigm_avx. rewrite <- map_app. f_equal. symmetry. apply sublist_split; lia.
Qed.

Lemma loop_step : forall (A : list fp32) K k r ip op ip2 op2,
  0 <= k -> 8 <= r -> k + r = K -> K = Zlength A ->
  ip2 = ip + k * 4 -> op2 = op + k * 4 ->
  FloatArray.full op2 8 (sigm_avx (sublist 0 8 (sublist k K A))) **
  FloatArray.full ip2 8 (sublist 0 8 (sublist k K A)) **
  FloatArray.full (ip2 + 8 * 4) (r - 8) (sublist 8 r (sublist k K A)) **
  FloatArray.full ip k (sublist 0 k A) **
  FloatArray.full op k (sigm_avx (sublist 0 k A))
  |-- FloatArray.full ip (k + 8) (sublist 0 (k + 8) A) **
      FloatArray.full (ip2 + 8 * 4) (r - 8) (sublist (k + 8) K A) **
      FloatArray.full op (k + 8) (sigm_avx (sublist 0 (k + 8) A)).
Proof.
  intros A K k r ip op ip2 op2 Hk Hr HK HA Hip Hop.
  subst ip2 op2.
  pose proof (Zlength_nonneg A) as HA0.
  assert (S1 : sublist 0 8 (sublist k K A) = sublist k (k + 8) A).
  { rewrite (sublist_sublist (of32 0) A 0 8 k K) by lia. replace (0 + k) with k by lia. replace (8 + k) with (k + 8) by lia. reflexivity. }
  assert (S2 : sublist 8 r (sublist k K A) = sublist (k + 8) K A).
  { rewrite (sublist_sublist (of32 0) A 8 r k K) by lia. replace (r + k) with K by lia. replace (8 + k) with (k + 8) by lia. reflexivity. }
  rewrite S1, S2.
  assert (Hi : FloatArray.full ip k (sublist 0 k A) ** FloatArray.full (ip + k * 4) 8 (sublist k (k + 8) A)
               |-- FloatArray.full ip (k + 8) (sublist 0 (k + 8) A)).
  { pose proof (FloatArray.full_merge_to_full ip k (k + 8) (sublist 0 k A) (sublist k (k + 8) A)) as H.
    replace (k + 8 - k) with 8 in H by lia.
    rewrite <- (sublist_split 0 (k + 8) k A) in H by lia.
    apply H. lia. }
  assert (Ho : FloatArray.full op k (sigm_avx (sublist 0 k A)) ** FloatArray.full (op + k * 4) 8 (sigm_avx (sublist k (k + 8) A))
               |-- FloatArray.full op (k + 8) (sigm_avx (sublist 0 (k + 8) A))).
  { pose proof (FloatArray.full_merge_to_full op k (k + 8) (sigm_avx (sublist 0 k A)) (sigm_avx (sublist k (k + 8) A))) as H.
    replace (k + 8 - k) with 8 in H by lia.
    rewrite (sigm_split A k (k + 8)) in H by lia.
    apply H. lia. }
  sep_apply Hi. sep_apply Ho.
  cancel.
Qed.

Lemma shr2_exact : forall b, b % 4 = 0 -> b - 4 * Z.shiftr b 2 = 0.
Proof.
  intros b H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4.
  pose proof (Z.quot_rem b 4 ltac:(lia)) as Q.
  pose proof (Z.div_mod b 4 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound b 4 ltac:(lia)) as B.
  assert (R : Z.rem b 4 = 0) by exact H.
  lia.
Qed.

Lemma mergeF : forall (A : list fp32) ip k n, 0 <= k -> 0 <= n -> k + n <= Zlength A ->
  FloatArray.full ip k (sublist 0 k A) ** FloatArray.full (ip + k * 4) n (sublist k (k + n) A)
  |-- FloatArray.full ip (k + n) (sublist 0 (k + n) A).
Proof.
  intros A ip k n Hk Hn HA.
  pose proof (FloatArray.full_merge_to_full ip k (k + n) (sublist 0 k A) (sublist k (k + n) A)) as H.
  replace (k + n - k) with n in H by lia.
  rewrite <- (sublist_split 0 (k + n) k A) in H by lia.
  apply H. lia.
Qed.

Lemma mergeO : forall (A : list fp32) op k n, 0 <= k -> 0 <= n -> k + n <= Zlength A ->
  FloatArray.full op k (sigm_avx (sublist 0 k A)) ** FloatArray.full (op + k * 4) n (sigm_avx (sublist k (k + n) A))
  |-- FloatArray.full op (k + n) (sigm_avx (sublist 0 (k + n) A)).
Proof.
  intros A op k n Hk Hn HA.
  pose proof (FloatArray.full_merge_to_full op k (k + n) (sigm_avx (sublist 0 k A)) (sigm_avx (sublist k (k + n) A))) as H.
  replace (k + n - k) with n in H by lia.
  rewrite (sigm_split A k (k + n)) in H by lia.
  apply H. lia.
Qed.

Lemma loop_step16 : forall (A : list fp32) K k r ip op ip2 op2,
  0 <= k -> 16 <= r -> k + r = K -> K = Zlength A ->
  ip2 = ip + k * 4 -> op2 = op + k * 4 ->
  FloatArray.undef_full (op2 + (8 + 8) * 4) (r - 8 - 8) **
  FloatArray.full (op2 + 8 * 4) 8 (sigm_avx (sublist 0 8 (sublist 8 r (sublist k K A)))) **
  FloatArray.full op2 8 (sigm_avx (sublist 0 8 (sublist k K A))) **
  FloatArray.full (ip2 + 8 * 4) 8 (sublist 0 8 (sublist 8 r (sublist k K A))) **
  FloatArray.full (ip2 + (8 + 8) * 4) (r - 8 - 8) (sublist 8 (r - 8) (sublist 8 r (sublist k K A))) **
  FloatArray.full ip2 8 (sublist 0 8 (sublist k K A)) **
  FloatArray.full ip k (sublist 0 k A) **
  FloatArray.full op k (sigm_avx (sublist 0 k A))
  |-- FloatArray.full ip (k + 16) (sublist 0 (k + 16) A) **
      FloatArray.full (ip2 + 16 * 4) (r - 16) (sublist (k + 16) K A) **
      FloatArray.full op (k + 16) (sigm_avx (sublist 0 (k + 16) A)) **
      FloatArray.undef_full (op2 + 16 * 4) (r - 16).
Proof.
  intros A K k r ip op ip2 op2 Hk Hr HK HA Hip Hop.
  subst ip2 op2.
  pose proof (Zlength_nonneg A) as HA0.
  assert (S0 : sublist 0 8 (sublist k K A) = sublist k (k + 8) A).
  { rewrite (sublist_sublist (of32 0) A 0 8 k K) by lia. replace (0 + k) with k by lia. replace (8 + k) with (k + 8) by lia. reflexivity. }
  assert (S3 : sublist 8 r (sublist k K A) = sublist (k + 8) K A).
  { rewrite (sublist_sublist (of32 0) A 8 r k K) by lia. replace (r + k) with K by lia. replace (8 + k) with (k + 8) by lia. reflexivity. }
  rewrite S3, S0.
  assert (S1 : sublist 0 8 (sublist (k + 8) K A) = sublist (k + 8) (k + 8 + 8) A).
  { rewrite (sublist_sublist (of32 0) A 0 8 (k + 8) K) by lia. replace (0 + (k + 8)) with (k + 8) by lia. replace (8 + (k + 8)) with (k + 8 + 8) by lia. reflexivity. }
  assert (S2 : sublist 8 (r - 8) (sublist (k + 8) K A) = sublist (k + 8 + 8) K A).
  { rewrite (sublist_sublist (of32 0) A 8 (r - 8) (k + 8) K) by lia. replace (r - 8 + (k + 8)) with K by lia. replace (8 + (k + 8)) with (k + 8 + 8) by lia. reflexivity. }
  rewrite S1, S2.
  replace (k + 16) with (k + 8 + 8) by lia.
  replace (r - 16) with (r - 8 - 8) by lia.
  change (8 + 8) with 16.
  pose proof (mergeF A ip k 8 ltac:(lia) ltac:(lia) ltac:(lia)) as M1.
  pose proof (mergeF A ip (k + 8) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as M2.
  pose proof (mergeO A op k 8 ltac:(lia) ltac:(lia) ltac:(lia)) as N1.
  pose proof (mergeO A op (k + 8) 8 ltac:(lia) ltac:(lia) ltac:(lia)) as N2.
  replace (ip + (k + 8) * 4) with (ip + k * 4 + 8 * 4) in M2 by lia.
  replace (op + (k + 8) * 4) with (op + k * 4 + 8 * 4) in N2 by lia.
  sep_apply M1. sep_apply M2. sep_apply N1. sep_apply N2.
  cancel.
Qed.
