(* Named lane / list functions of the x86 (AVX2) intrinsic contracts used by xnn_qs8_f32_vcvt_ukernel__avx2_u16.
   A __m256 / __m256i / __m128 / __m128i value is a list of 8 / 8 / 4 / 4 32-bit lane patterns (Z in [0, 2^32));
   float lanes are carried as bit patterns.  Every list function applies one named per-lane function to the lanes, or
   moves lanes.  Faithfulness: difftest against gcc -mavx2 on this host (difftest/ in the package), not a proof.
   Environment: MXCSR RNE, DAZ/FTZ off.  fp32_mul has a canonical NaN (payload not modelled). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From VcvtLanes Require Import LaneBase LaneLists FpCompute.
Import ListNotations.
Local Open Scope Z_scope.

Definition amap1 (f : Z -> Z) (n : Z) (X : list Z) : list Z := agen n (fun j => f (Znth j X 0)).
Definition amap2 (f : Z -> Z -> Z) (n : Z) (X Y : list Z) : list Z :=
  agen n (fun j => f (Znth j X 0) (Znth j Y 0)).

(* ---- per-lane functions ---- *)
Definition x_byte (T : list Z) (i : Z) : Z := Znth i T 0 mod 256.
(* little-endian packing of 4 consecutive bytes into a 32-bit lane *)
Definition x_pack4 (T : list Z) (i : Z) : Z :=
  x_byte T i + 256 * x_byte T (i + 1) + 65536 * x_byte T (i + 2) + 16777216 * x_byte T (i + 3).
(* byte j (0..3) of a 32-bit lane *)
Definition x_ubyte (w j : Z) : Z := (w / (256 ^ j)) mod 256.
Definition x_s8 (b : Z) : Z := if b <? 128 then b else b - 256.
(* _mm256_cvtepi8_epi32 lane: sign-extend a byte to a 32-bit pattern *)
Definition x_cvt8_lane (b : Z) : Z := x_s8 b mod M32.
(* _mm256_sub_epi32 lane *)
Definition x_sub_lane (a b : Z) : Z := (a - b) mod M32.
(* _mm256_cvtepi32_ps lane: int32 pattern -> binary32 bits, round to nearest even *)
Definition x_cvtps_lane (a : Z) : Z := bits32 (fp32_of_Z (s32 a)).
(* _mm256_mul_ps lane *)
Definition x_mul_lane (a b : Z) : Z := bits32 (fp32_mul (of32 a) (of32 b)).

(* ---- list functions ---- *)
(* _mm256_set1_epi32(v), _mm256_set1_ps(s) *)
Definition avx_set1_epi32_list (v : Z) : list Z := agen 8 (fun _ => v mod M32).
Definition avx_set1_list (s : fp32) : list Z := agen 8 (fun _ => bits32 s).
(* _mm_loadl_epi64 from the int8 array T at byte offset i: lanes 0,1 pack bytes i..i+7, lanes 2,3 are zero *)
Definition avx_loadl_epi64_list (T : list Z) (i : Z) : list Z := [x_pack4 T i; x_pack4 T (i + 4); 0; 0].
(* _mm256_cvtepi8_epi32 of the low 8 bytes of a __m128i *)
Definition avx_cvtepi8_epi32_list (X : list Z) : list Z :=
  agen 8 (fun j => x_cvt8_lane (x_ubyte (Znth (j / 4) X 0) (j mod 4))).
Definition avx_sub_epi32_list (X Y : list Z) : list Z := amap2 x_sub_lane 8 X Y.
Definition avx_cvtepi32_ps_list (X : list Z) : list Z := amap1 x_cvtps_lane 8 X.
Definition avx_mul_list (X Y : list Z) : list Z := amap2 x_mul_lane 8 X Y.
(* _mm256_mul_ps contract relation: every lane of the result R is the IEEE product of the input lanes, except that a
   NaN product may be any NaN (NaN sign/payload is not pinned down, see LaneBase.fp32_mul_ok) *)
Definition x_mul_ok (a b r : Z) : Prop := 0 <= r < M32 /\ fp32_mul_ok (of32 a) (of32 b) (of32 r).
Definition avx_mul_ok (X Y R : list Z) : Prop :=
  Zlength R = 8 /\ forall j, 0 <= j < 8 -> x_mul_ok (Znth j X 0) (Znth j Y 0) (Znth j R 0).
(* stores: lane j as a float *)
Definition avx_storeu256_list (V : list Z) : list fp32 := agen 8 (fun j => of32 (Znth j V 0)).
Definition avx_storeu128_list (V : list Z) : list fp32 := agen 4 (fun j => of32 (Znth j V 0)).
Definition avx_storel_pi_list (V : list Z) : list fp32 := agen 2 (fun j => of32 (Znth j V 0)).
Definition avx_store_ss_list (V : list Z) : list fp32 := agen 1 (fun j => of32 (Znth j V 0)).
(* _mm256_castps256_ps128 / _mm256_extractf128_ps(., 1): low / high 128 bits *)
Definition avx_cast256_128_list (X : list Z) : list Z := agen 4 (fun j => Znth j X 0).
Definition avx_extractf128_hi_list (X : list Z) : list Z := agen 4 (fun j => Znth (j + 4) X 0).
(* _mm_movehl_ps(A, B) = [B2, B3, A2, A3] *)
Definition avx_movehl_list (A B : list Z) : list Z :=
  agen 4 (fun j => if j <? 2 then Znth (j + 2) B 0 else Znth j A 0).

(* the value the AVX2 kernel writes (as a bit pattern) for input element x with zero point zp and scale sc *)
Definition x_laneb (zp : Z) (sc : fp32) (x : Z) : Z :=
  x_mul_lane (x_cvtps_lane (x_sub_lane (x_cvt8_lane (x mod 256)) (zp mod M32))) (bits32 sc).
Definition x_lane (zp : Z) (sc : fp32) (x : Z) : fp32 := of32 (x_laneb zp sc x).

Definition cvt_avx_list (zp : Z) (sc : fp32) (X : list Z) : list fp32 := map (x_lane zp sc) X.
(* lane relation of the kernel output: l is the _mm256_mul_ps result lane for input element x *)
Definition x_lane_ok (zp : Z) (sc : fp32) (x : Z) (l : fp32) : Prop :=
  fp32_mul_ok (of32 (x_cvtps_lane (x_sub_lane (x_cvt8_lane (x mod 256)) (zp mod M32)))) sc l.
Definition cvt_avx_rel (zp : Z) (sc : fp32) (X : list Z) (L : list fp32) : Prop := cvt_rel (x_lane_ok zp sc) X L.
Definition cvt_pref_a (zp : Z) (sc : fp32) (X : list Z) (k : Z) (L : list fp32) : Prop :=
  cvt_pref (x_lane_ok zp sc) X k L.

(* ---- lengths ---- *)
Lemma Zlength_avx_storeu256_list : forall V, Zlength (avx_storeu256_list V) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_storeu128_list : forall V, Zlength (avx_storeu128_list V) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_storel_pi_list : forall V, Zlength (avx_storel_pi_list V) = 2.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_store_ss_list : forall V, Zlength (avx_store_ss_list V) = 1.
Proof. intros. apply Zlength_agen; lia. Qed.

(* ---- lane values ---- *)
Lemma Znth_avx_set1_epi32 : forall v j, 0 <= j < 8 -> Znth j (avx_set1_epi32_list v) 0 = v mod M32.
Proof. intros. unfold avx_set1_epi32_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_set1 : forall s j, 0 <= j < 8 -> Znth j (avx_set1_list s) 0 = bits32 s.
Proof. intros. unfold avx_set1_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_sub_epi32 : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_sub_epi32_list X Y) 0 = x_sub_lane (Znth j X 0) (Znth j Y 0).
Proof. intros. unfold avx_sub_epi32_list, amap2. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_cvtepi32_ps : forall X j, 0 <= j < 8 ->
  Znth j (avx_cvtepi32_ps_list X) 0 = x_cvtps_lane (Znth j X 0).
Proof. intros. unfold avx_cvtepi32_ps_list, amap1. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_mul : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_mul_list X Y) 0 = x_mul_lane (Znth j X 0) (Znth j Y 0).
Proof. intros. unfold avx_mul_list, amap2. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_storeu256 : forall V j, 0 <= j < 8 -> Znth j (avx_storeu256_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storeu256_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_storeu128 : forall V j, 0 <= j < 4 -> Znth j (avx_storeu128_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storeu128_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_storel_pi : forall V j, 0 <= j < 2 -> Znth j (avx_storel_pi_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storel_pi_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_store_ss : forall V j, 0 <= j < 1 -> Znth j (avx_store_ss_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_store_ss_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_cast256_128 : forall X j, 0 <= j < 4 -> Znth j (avx_cast256_128_list X) 0 = Znth j X 0.
Proof. intros. unfold avx_cast256_128_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_extractf128_hi : forall X j, 0 <= j < 4 ->
  Znth j (avx_extractf128_hi_list X) 0 = Znth (j + 4) X 0.
Proof. intros. unfold avx_extractf128_hi_list. rewrite Znth_agen by lia. reflexivity. Qed.
Lemma Znth_avx_movehl : forall A B j, 0 <= j < 4 ->
  Znth j (avx_movehl_list A B) 0 = if j <? 2 then Znth (j + 2) B 0 else Znth j A 0.
Proof. intros. unfold avx_movehl_list. rewrite Znth_agen by lia. reflexivity. Qed.

(* byte unpacking of the packed 32-bit lanes *)
Lemma x_ubyte_pack : forall u0 u1 u2 u3, 0 <= u0 < 256 -> 0 <= u1 < 256 -> 0 <= u2 < 256 -> 0 <= u3 < 256 ->
  x_ubyte (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) 0 = u0 /\
  x_ubyte (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) 1 = u1 /\
  x_ubyte (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) 2 = u2 /\
  x_ubyte (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) 3 = u3.
Proof.
  intros u0 u1 u2 u3 H0 H1 H2 H3. unfold x_ubyte.
  change (256 ^ 0) with 1. change (256 ^ 1) with 256. change (256 ^ 2) with 65536. change (256 ^ 3) with 16777216.
  repeat split; Z.to_euclidean_division_equations; nia.
Qed.

Lemma x_byte_range : forall T i, 0 <= x_byte T i < 256.
Proof. intros. unfold x_byte. apply Z.mod_pos_bound. lia. Qed.

Lemma x_ubyte_pack4 : forall T i j, 0 <= j < 4 -> x_ubyte (x_pack4 T i) j = x_byte T (i + j).
Proof.
  intros T i j Hj. unfold x_pack4.
  pose proof (x_byte_range T i) as B0. pose proof (x_byte_range T (i + 1)) as B1.
  pose proof (x_byte_range T (i + 2)) as B2. pose proof (x_byte_range T (i + 3)) as B3.
  pose proof (x_ubyte_pack _ _ _ _ B0 B1 B2 B3) as [P0 [P1 [P2 P3]]].
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [E | [E | [E | E]]] by lia; subst j.
  - rewrite P0. rewrite Z.add_0_r. reflexivity.
  - rewrite P1. reflexivity.
  - rewrite P2. reflexivity.
  - rewrite P3. reflexivity.
Qed.

Lemma Znth_cvtepi8_loadl : forall T i j, 0 <= j < 8 ->
  Znth j (avx_cvtepi8_epi32_list (avx_loadl_epi64_list T i)) 0 = x_cvt8_lane (Znth (i + j) T 0 mod 256).
Proof.
  intros T i j Hj. unfold avx_cvtepi8_epi32_list. rewrite Znth_agen by lia.
  unfold avx_loadl_epi64_list.
  destruct (Z_lt_ge_dec j 4) as [Hl | Hg].
  - rewrite (Z.div_small j 4) by lia. rewrite (Z.mod_small j 4) by lia.
    change (Znth 0 [x_pack4 T i; x_pack4 T (i + 4); 0; 0] 0) with (x_pack4 T i).
    rewrite x_ubyte_pack4 by lia. reflexivity.
  - assert (E1 : j / 4 = 1) by (Z.to_euclidean_division_equations; lia).
    assert (E2 : j mod 4 = j - 4) by (Z.to_euclidean_division_equations; lia).
    rewrite E1, E2.
    change (Znth 1 [x_pack4 T i; x_pack4 T (i + 4); 0; 0] 0) with (x_pack4 T (i + 4)).
    rewrite x_ubyte_pack4 by lia. unfold x_byte. replace (i + 4 + (j - 4)) with (i + j) by lia. reflexivity.
Qed.

(* ---- the kernel pipeline lane by lane ---- *)
Lemma s8_of_mod256 : forall x, -128 <= x <= 127 -> x_s8 (x mod 256) = x.
Proof.
  intros x Hx. unfold x_s8.
  destruct (Z_lt_ge_dec x 0).
  - assert (x mod 256 = x + 256) by (Z.to_euclidean_division_equations; lia).
    rewrite H. destruct (x + 256 <? 128) eqn:E; [apply Z.ltb_lt in E; lia | lia].
  - rewrite Z.mod_small by lia. destruct (x <? 128) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Lemma Znth_vec8 : forall T i zp sc j, 0 <= j < 8 ->
  Znth j (avx_mul_list (avx_cvtepi32_ps_list (avx_sub_epi32_list
            (avx_cvtepi8_epi32_list (avx_loadl_epi64_list T i)) (avx_set1_epi32_list zp))) (avx_set1_list sc)) 0
  = x_laneb zp sc (Znth (i + j) T 0).
Proof.
  intros. rewrite Znth_avx_mul by lia. rewrite Znth_avx_cvtepi32_ps by lia. rewrite Znth_avx_sub_epi32 by lia.
  rewrite Znth_cvtepi8_loadl by lia. rewrite Znth_avx_set1_epi32 by lia. rewrite Znth_avx_set1 by lia.
  reflexivity.
Qed.

(* one lane of the 8-lane product vector of the kernel pipeline *)
Lemma Znth_vec8_ok : forall T i zp sc R j idx,
  avx_mul_ok (avx_cvtepi32_ps_list (avx_sub_epi32_list
            (avx_cvtepi8_epi32_list (avx_loadl_epi64_list T i)) (avx_set1_epi32_list zp))) (avx_set1_list sc) R ->
  0 <= j < 8 -> idx = i + j ->
  x_lane_ok zp sc (Znth idx T 0) (of32 (Znth j R 0)).
Proof.
  intros T i zp sc R j idx [_ HR] Hj Hidx. subst idx.
  specialize (HR j Hj) as [_ H].
  rewrite Znth_avx_cvtepi32_ps in H by lia. rewrite Znth_avx_sub_epi32 in H by lia.
  rewrite Znth_cvtepi8_loadl in H by lia. rewrite Znth_avx_set1_epi32 in H by lia. rewrite Znth_avx_set1 in H by lia.
  rewrite of32_bits32 in H. exact H.
Qed.

Lemma cvt_pref_a_nil : forall zp sc X, cvt_pref_a zp sc X 0 nil.
Proof. intros. apply cvt_pref_nil. Qed.

Lemma cvt_pref_a_rel : forall zp sc X k L, cvt_pref_a zp sc X k L -> 0 <= k -> k <= Zlength X ->
  cvt_avx_rel zp sc (sublist 0 k X) L.
Proof. intros. exact (cvt_pref_rel _ _ _ _ H H0 H1). Qed.

Lemma cvt_pref_a_s8 : forall zp sc X k L V,
  cvt_pref_a zp sc X k L ->
  (forall j, 0 <= j < 8 -> x_lane_ok zp sc (Znth (k + j) X 0) (of32 (Znth j V 0))) ->
  cvt_pref_a zp sc X (k + 8) (L ++ avx_storeu256_list V).
Proof.
  intros zp sc X k L V H Hv.
  apply (cvt_pref_app _ _ _ _ _ 8 H); [lia | apply Zlength_avx_storeu256_list |].
  intros j Hj. rewrite Znth_avx_storeu256 by lia. apply Hv. lia.
Qed.

Lemma cvt_pref_a_s4 : forall zp sc X k L V,
  cvt_pref_a zp sc X k L ->
  (forall j, 0 <= j < 4 -> x_lane_ok zp sc (Znth (k + j) X 0) (of32 (Znth j V 0))) ->
  cvt_pref_a zp sc X (k + 4) (L ++ avx_storeu128_list V).
Proof.
  intros zp sc X k L V H Hv.
  apply (cvt_pref_app _ _ _ _ _ 4 H); [lia | apply Zlength_avx_storeu128_list |].
  intros j Hj. rewrite Znth_avx_storeu128 by lia. apply Hv. lia.
Qed.

Lemma cvt_pref_a_s2 : forall zp sc X k L V,
  cvt_pref_a zp sc X k L ->
  (forall j, 0 <= j < 2 -> x_lane_ok zp sc (Znth (k + j) X 0) (of32 (Znth j V 0))) ->
  cvt_pref_a zp sc X (k + 2) (L ++ avx_storel_pi_list V).
Proof.
  intros zp sc X k L V H Hv.
  apply (cvt_pref_app _ _ _ _ _ 2 H); [lia | apply Zlength_avx_storel_pi_list |].
  intros j Hj. rewrite Znth_avx_storel_pi by lia. apply Hv. lia.
Qed.

Lemma cvt_pref_a_s1 : forall zp sc X k L V,
  cvt_pref_a zp sc X k L ->
  (forall j, 0 <= j < 1 -> x_lane_ok zp sc (Znth (k + j) X 0) (of32 (Znth j V 0))) ->
  cvt_pref_a zp sc X (k + 1) (L ++ avx_store_ss_list V).
Proof.
  intros zp sc X k L V H Hv.
  apply (cvt_pref_app _ _ _ _ _ 1 H); [lia | apply Zlength_avx_store_ss_list |].
  intros j Hj. rewrite Znth_avx_store_ss by lia. apply Hv. lia.
Qed.
