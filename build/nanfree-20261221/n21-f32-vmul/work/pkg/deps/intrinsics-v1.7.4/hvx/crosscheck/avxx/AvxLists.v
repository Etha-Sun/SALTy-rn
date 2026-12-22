(* List-level (whole-register) functions used by the AVX intrinsic contracts of the QCP model.
   A __m256/__m128/__m256i value is a list of 8/4/8 32-bit lane patterns (Z in [0,2^32)); float lanes are carried
   as bit patterns.  Each *_list function applies one named per-lane function of AvxLanes.v to every lane
   (lanes only moved, never computed, are plain Znth copies).  There is no tail: AVX instructions are total on all
   lanes, except _mm256_castps128_ps256 whose upper 128 bits are undefined (contract: a fresh list T).
   Faithfulness of the per-lane functions: difftest ok_<op> (DiffCheck.v); of the list-level lane layout and data
   movement: difftest ok_l_<op> (DiffListCheck.v, gcc -mavx on this host).  Neither is a proof about the CPU. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From AvxX Require Import LaneBase AvxLanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition agen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).
Definition amap1 (f : Z -> Z) (n : Z) (X : list Z) : list Z := agen n (fun j => f (Znth j X 0)).
Definition amap2 (f : Z -> Z -> Z) (n : Z) (X Y : list Z) : list Z :=
  agen n (fun j => f (Znth j X 0) (Znth j Y 0)).
Definition amap3 (f : Z -> Z -> Z -> Z) (n : Z) (X Y M : list Z) : list Z :=
  agen n (fun j => f (Znth j X 0) (Znth j Y 0) (Znth j M 0)).

(* ---- memory <-> register ---- *)
(* _mm256_loadu_ps: lane j = bit pattern of the j-th float *)
Definition avx_loadu256_list (L : list fp32) : list Z := agen 8 (fun j => bits32 (Znth j L (of32 0))).
(* _mm256_loadu_si256 from an int32_t table T at element offset i: lane j = T[i+j] as a 32-bit pattern *)
Definition avx_loadu_i256_list (T : list Z) (i : Z) : list Z := agen 8 (fun j => Znth (i + j) T 0 mod M32).
(* _mm256_maskload_ps: lane j = the float at j if the sign bit of mask lane j is set, else +0; the (readable)
   array L is only consulted for lanes whose mask is set *)
Definition avx_maskload_lane (m : Z) (x : fp32) : Z := if Z.testbit m 31 then bits32 x else 0.
Definition avx_maskload_list (M : list Z) (L : list fp32) : list Z :=
  agen 8 (fun j => avx_maskload_lane (Znth j M 0) (Znth j L (of32 0))).
(* the mask list that selects exactly the first k lanes *)
Definition avx_prefix_mask_list (k : Z) : list Z := agen 8 (fun j => if j <? k then 4294967295 else 0).
(* stores: lane j (j < n) as a float *)
Definition avx_storeu256_list (V : list Z) : list fp32 := agen 8 (fun j => of32 (Znth j V 0)).
Definition avx_storeu128_list (V : list Z) : list fp32 := agen 4 (fun j => of32 (Znth j V 0)).
Definition avx_storel_pi_list (V : list Z) : list fp32 := agen 2 (fun j => of32 (Znth j V 0)).
Definition avx_store_ss_list (V : list Z) : list fp32 := agen 1 (fun j => of32 (Znth j V 0)).

(* ---- arithmetic / bitwise (256-bit) ---- *)
Definition avx_set1_list (s : fp32) : list Z := agen 8 (fun _ => bits32 s).
(* _mm256_set1_epi32(i) (int argument) *)
Definition avx_set1_epi32_list (i : Z) : list Z := agen 8 (fun _ => avx_set1_epi32 i).
(* _mm256_castsi256_ps / _mm256_castps_si256: lane bit patterns unchanged *)
Definition avx_castsi256_ps_list (X : list Z) : list Z := amap1 (fun a => bits32 (avx_castsi_ps a)) 8 X.
Definition avx_add_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_add_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_sub_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_sub_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_mul_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_mul_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_div_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_div_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_and_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_and_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_or_list (X Y : list Z) : list Z := amap2 (fun a b => bits32 (avx_or_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_andnot_list (X Y : list Z) : list Z :=
  amap2 (fun a b => bits32 (avx_andnot_ps (of32 a) (of32 b))) 8 X Y.
Definition avx_cmp_lt_os_list (X Y : list Z) : list Z :=
  amap2 (fun a b => bits32 (avx_cmp_lt_os (of32 a) (of32 b))) 8 X Y.
Definition avx_blendv_list (X Y M : list Z) : list Z :=
  amap3 (fun a b m => bits32 (avx_blendv_ps (of32 a) (of32 b) (of32 m))) 8 X Y M.

(* ---- width changes and casts ---- *)
(* _mm256_castps256_ps128 / _mm256_extractf128_ps(.,1): low / high 128 bits *)
Definition avx_cast256_128_list (X : list Z) : list Z := agen 4 (fun j => Znth j X 0).
Definition avx_extractf128_hi_list (X : list Z) : list Z := agen 4 (fun j => Znth (j + 4) X 0).
(* _mm256_castps128_ps256: low 4 lanes are the argument, the upper 4 are undefined (the contract adds a fresh tail) *)
Definition avx_cast128_256_lo_list (X : list Z) : list Z := agen 4 (fun j => Znth j X 0).
(* _mm256_insertf128_ps(A, B, 1): lanes 0..3 of A, then lanes 0..3 of B *)
Definition avx_insertf128_hi_list (A B : list Z) : list Z :=
  agen 4 (fun j => Znth j A 0) ++ agen 4 (fun j => Znth j B 0).
Definition avx_castps_si128_list (X : list Z) : list Z := amap1 (fun a => avx_castps_si (of32 a)) 4 X.
Definition avx_castsi128_ps_list (X : list Z) : list Z := amap1 (fun a => bits32 (avx_castsi_ps a)) 4 X.
(* _mm_slli_epi32(X, c) on 4 lanes *)
Definition avx_slli128_list (X : list Z) (c : Z) : list Z := amap1 (fun a => avx_slli_epi32 a c) 4 X.
(* _mm_movehl_ps(A, B) = [B2, B3, A2, A3] *)
Definition avx_movehl_list (A B : list Z) : list Z :=
  agen 4 (fun j => if j <? 2 then Znth (j + 2) B 0 else Znth j A 0).

(* ---- generic list facts ---- *)
Lemma Zlength_agen : forall {A : Type} n (g : Z -> A), 0 <= n -> Zlength (agen n g) = n.
Proof.
  intros A n g H. unfold agen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_agen : forall {A : Type} n (g : Z -> A) j d, 0 <= j < n -> Znth j (agen n g) d = g j.
Proof.
  intros A n g j d H. unfold agen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

Lemma Znth_app_agen : forall {A : Type} n (g : Z -> A) (T : list A) j d,
  0 <= j < n -> Znth j (agen n g ++ T) d = g j.
Proof. intros. rewrite app_Znth1 by (rewrite Zlength_agen; lia). apply Znth_agen; lia. Qed.

Lemma Znth_agen_app_hi : forall {A : Type} n m (g : Z -> A) (h : Z -> A) j d,
  0 <= n -> n <= j < n + m -> 0 <= m -> Znth j (agen n g ++ agen m h) d = h (j - n).
Proof.
  intros. rewrite app_Znth2 by (rewrite Zlength_agen; lia). rewrite Zlength_agen by lia.
  apply Znth_agen; lia.
Qed.

(* ---- lengths ---- *)
Lemma Zlength_avx_loadu256_list : forall L, Zlength (avx_loadu256_list L) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_loadu_i256_list : forall T i, Zlength (avx_loadu_i256_list T i) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_maskload_list : forall M L, Zlength (avx_maskload_list M L) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_prefix_mask_list : forall k, Zlength (avx_prefix_mask_list k) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_storeu256_list : forall V, Zlength (avx_storeu256_list V) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_storeu128_list : forall V, Zlength (avx_storeu128_list V) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_storel_pi_list : forall V, Zlength (avx_storel_pi_list V) = 2.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_store_ss_list : forall V, Zlength (avx_store_ss_list V) = 1.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_set1_list : forall s, Zlength (avx_set1_list s) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_add_list : forall X Y, Zlength (avx_add_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_sub_list : forall X Y, Zlength (avx_sub_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_mul_list : forall X Y, Zlength (avx_mul_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_div_list : forall X Y, Zlength (avx_div_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_and_list : forall X Y, Zlength (avx_and_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_set1_epi32_list : forall i, Zlength (avx_set1_epi32_list i) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_castsi256_ps_list : forall X, Zlength (avx_castsi256_ps_list X) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_or_list : forall X Y, Zlength (avx_or_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_andnot_list : forall X Y, Zlength (avx_andnot_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_cmp_lt_os_list : forall X Y, Zlength (avx_cmp_lt_os_list X Y) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_blendv_list : forall X Y M, Zlength (avx_blendv_list X Y M) = 8.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_cast256_128_list : forall X, Zlength (avx_cast256_128_list X) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_extractf128_hi_list : forall X, Zlength (avx_extractf128_hi_list X) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_cast128_256_lo_list : forall X, Zlength (avx_cast128_256_lo_list X) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_insertf128_hi_list : forall A B, Zlength (avx_insertf128_hi_list A B) = 8.
Proof.
  intros. unfold avx_insertf128_hi_list. rewrite Zlength_app, !Zlength_agen by lia. reflexivity.
Qed.
Lemma Zlength_avx_castps_si128_list : forall X, Zlength (avx_castps_si128_list X) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_castsi128_ps_list : forall X, Zlength (avx_castsi128_ps_list X) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_slli128_list : forall X c, Zlength (avx_slli128_list X c) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.
Lemma Zlength_avx_movehl_list : forall A B, Zlength (avx_movehl_list A B) = 4.
Proof. intros. apply Zlength_agen; lia. Qed.

Create HintDb avxlen.
#[global] Hint Rewrite (@Zlength_app Z) Zlength_avx_loadu256_list Zlength_avx_loadu_i256_list
  Zlength_avx_maskload_list Zlength_avx_prefix_mask_list Zlength_avx_storeu256_list Zlength_avx_storeu128_list
  Zlength_avx_storel_pi_list Zlength_avx_store_ss_list Zlength_avx_set1_list Zlength_avx_add_list
  Zlength_avx_and_list Zlength_avx_set1_epi32_list Zlength_avx_castsi256_ps_list Zlength_avx_sub_list Zlength_avx_mul_list Zlength_avx_div_list Zlength_avx_or_list Zlength_avx_andnot_list
  Zlength_avx_cmp_lt_os_list Zlength_avx_blendv_list Zlength_avx_cast256_128_list
  Zlength_avx_extractf128_hi_list Zlength_avx_cast128_256_lo_list Zlength_avx_insertf128_hi_list
  Zlength_avx_castps_si128_list Zlength_avx_castsi128_ps_list Zlength_avx_slli128_list
  Zlength_avx_movehl_list : avxlen.

(* ---- lane-wise values (j in range, no tail) ---- *)
Lemma Znth_avx_loadu256 : forall L j, 0 <= j < 8 ->
  Znth j (avx_loadu256_list L) 0 = bits32 (Znth j L (of32 0)).
Proof. intros. unfold avx_loadu256_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_loadu_i256 : forall T i j, 0 <= j < 8 ->
  Znth j (avx_loadu_i256_list T i) 0 = Znth (i + j) T 0 mod M32.
Proof. intros. unfold avx_loadu_i256_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_maskload : forall M L j, 0 <= j < 8 ->
  Znth j (avx_maskload_list M L) 0 = avx_maskload_lane (Znth j M 0) (Znth j L (of32 0)).
Proof. intros. unfold avx_maskload_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_prefix_mask : forall k j, 0 <= j < 8 ->
  Znth j (avx_prefix_mask_list k) 0 = if j <? k then 4294967295 else 0.
Proof. intros. unfold avx_prefix_mask_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_storeu256 : forall V j, 0 <= j < 8 -> Znth j (avx_storeu256_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storeu256_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_storeu128 : forall V j, 0 <= j < 4 -> Znth j (avx_storeu128_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storeu128_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_storel_pi : forall V j, 0 <= j < 2 -> Znth j (avx_storel_pi_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_storel_pi_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_store_ss : forall V j, 0 <= j < 1 -> Znth j (avx_store_ss_list V) (of32 0) = of32 (Znth j V 0).
Proof. intros. unfold avx_store_ss_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_set1 : forall s j, 0 <= j < 8 -> Znth j (avx_set1_list s) 0 = bits32 s.
Proof. intros. unfold avx_set1_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_add : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_add_list X Y) 0 = bits32 (avx_add_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_add_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_sub : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_sub_list X Y) 0 = bits32 (avx_sub_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_sub_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_mul : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_mul_list X Y) 0 = bits32 (avx_mul_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_mul_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_div : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_div_list X Y) 0 = bits32 (avx_div_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_div_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_and : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_and_list X Y) 0 = bits32 (avx_and_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_and_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_set1_epi32 : forall i j, 0 <= j < 8 -> Znth j (avx_set1_epi32_list i) 0 = avx_set1_epi32 i.
Proof. intros. unfold avx_set1_epi32_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_castsi256_ps : forall X j, 0 <= j < 8 ->
  Znth j (avx_castsi256_ps_list X) 0 = bits32 (avx_castsi_ps (Znth j X 0)).
Proof. intros. unfold avx_castsi256_ps_list, amap1. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_or : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_or_list X Y) 0 = bits32 (avx_or_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_or_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_andnot : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_andnot_list X Y) 0 = bits32 (avx_andnot_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_andnot_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_cmp_lt_os : forall X Y j, 0 <= j < 8 ->
  Znth j (avx_cmp_lt_os_list X Y) 0 = bits32 (avx_cmp_lt_os (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold avx_cmp_lt_os_list, amap2. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_blendv : forall X Y M j, 0 <= j < 8 ->
  Znth j (avx_blendv_list X Y M) 0 =
  bits32 (avx_blendv_ps (of32 (Znth j X 0)) (of32 (Znth j Y 0)) (of32 (Znth j M 0))).
Proof. intros. unfold avx_blendv_list, amap3. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_cast256_128 : forall X j, 0 <= j < 4 -> Znth j (avx_cast256_128_list X) 0 = Znth j X 0.
Proof. intros. unfold avx_cast256_128_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_extractf128_hi : forall X j, 0 <= j < 4 ->
  Znth j (avx_extractf128_hi_list X) 0 = Znth (j + 4) X 0.
Proof. intros. unfold avx_extractf128_hi_list. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_cast128_256_lo : forall X T j, 0 <= j < 4 ->
  Znth j (avx_cast128_256_lo_list X ++ T) 0 = Znth j X 0.
Proof. intros. unfold avx_cast128_256_lo_list. rewrite Znth_app_agen by lia. reflexivity. Qed.
Lemma Znth_avx_insertf128_lo : forall A B j, 0 <= j < 4 ->
  Znth j (avx_insertf128_hi_list A B) 0 = Znth j A 0.
Proof.
  intros. unfold avx_insertf128_hi_list. rewrite Znth_app_agen by lia. reflexivity.
Qed.
Lemma Znth_avx_insertf128_hi : forall A B j, 4 <= j < 8 ->
  Znth j (avx_insertf128_hi_list A B) 0 = Znth (j - 4) B 0.
Proof.
  intros. unfold avx_insertf128_hi_list.
  rewrite (Znth_agen_app_hi 4 4 (fun j => Znth j A 0) (fun j => Znth j B 0) j 0) by lia. reflexivity.
Qed.
Lemma Znth_avx_castps_si128 : forall X j, 0 <= j < 4 ->
  Znth j (avx_castps_si128_list X) 0 = avx_castps_si (of32 (Znth j X 0)).
Proof. intros. unfold avx_castps_si128_list, amap1. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_castsi128_ps : forall X j, 0 <= j < 4 ->
  Znth j (avx_castsi128_ps_list X) 0 = bits32 (avx_castsi_ps (Znth j X 0)).
Proof. intros. unfold avx_castsi128_ps_list, amap1. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_slli128 : forall X c j, 0 <= j < 4 ->
  Znth j (avx_slli128_list X c) 0 = avx_slli_epi32 (Znth j X 0) c.
Proof. intros. unfold avx_slli128_list, amap1. rewrite Znth_agen by lia; reflexivity. Qed.
Lemma Znth_avx_movehl : forall A B j, 0 <= j < 4 ->
  Znth j (avx_movehl_list A B) 0 = if j <? 2 then Znth (j + 2) B 0 else Znth j A 0.
Proof. intros. unfold avx_movehl_list. rewrite Znth_agen by lia; reflexivity. Qed.

Create HintDb avxznth.
#[global] Hint Rewrite Znth_avx_loadu256 Znth_avx_loadu_i256 Znth_avx_maskload Znth_avx_prefix_mask
  Znth_avx_set1 Znth_avx_and Znth_avx_set1_epi32 Znth_avx_castsi256_ps Znth_avx_add Znth_avx_sub Znth_avx_mul Znth_avx_div Znth_avx_or Znth_avx_andnot
  Znth_avx_cmp_lt_os Znth_avx_blendv Znth_avx_cast256_128 Znth_avx_extractf128_hi Znth_avx_cast128_256_lo
  Znth_avx_castps_si128 Znth_avx_castsi128_ps Znth_avx_slli128 using lia : avxznth.

(* the file-scope `static const int32_t mask_table_avx_f32[14] = {-1 x7, 0 x7}` of f32-avx-base.h *)
Definition avx_mask_table : list Z := repeat (-1) 7 ++ repeat 0 7.

(* the mask-table load at offset 7-k is the prefix mask of k lanes (k = 0..7) *)
Lemma avx_mask_table_prefix : forall k, 0 <= k <= 7 ->
  avx_loadu_i256_list avx_mask_table (7 - k) = avx_prefix_mask_list k.
Proof.
  intros k H.
  assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) as Hk by lia.
  destruct Hk as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst k; vm_compute; reflexivity.
Qed.
