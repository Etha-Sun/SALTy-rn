(* x86 (SSE/AVX) intrinsic contract library, named Coq functions (shared per ISA; f32-rmax-avx uses the max family).
   A __m256/__m128 value is a list of 8/4 lane bit patterns (Z in [0,2^32)); float lanes are carried as bit patterns.
   Each *_list function applies one named per-lane function to every lane (lanes only moved are plain Znth copies).
   Faithfulness of the per-lane function x86_maxps and of the list-level lane layout: differential tests against the
   real instructions (difftest/), recorded in contracts/intrinsics.json.  They are evidence, not proofs about the CPU.
   Environment premise (ledger.json): MXCSR DAZ/FTZ off (MAXPS treats denormal inputs as zero under DAZ). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From RmaxF32 Require Import LaneBase Core.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- per-lane functions ---- *)
Definition x86_iszero (z : Z) : bool := z mod 2147483648 =? 0.
(* a > b numerically: false when unordered; +0 and -0 are equal (so not greater) *)
Definition x86_fgt (a b : Z) : bool :=
  negb (isnanb a) && negb (isnanb b) && negb (x86_iszero a && x86_iszero b) && (key b <? key a).
(* MAXPS / MAXSS lane: a > b ? a : b  (unordered or equal returns the SECOND operand) *)
Definition x86_maxps (a b : Z) : Z := if x86_fgt a b then a else b.

Definition amap2 (f : Z -> Z -> Z) (n : Z) (X Y : list Z) : list Z :=
  vgen n (fun j => f (Znth j X 0) (Znth j Y 0)).

(* ---- memory <-> register ---- *)
(* _mm256_loadu_ps at element offset idx of the float array L: lane j = bit pattern of L[idx + j] *)
Definition avx_loadu_ps_list (L : list fp32) (idx : Z) : list Z := vgen 8 (fun j => bits32 (Znth (idx + j) L fz)).
Definition avx_set1_list (s : fp32) : list Z := vgen 8 (fun _ => bits32 s).

(* ---- max family ---- *)
Definition avx_max256_list (X Y : list Z) : list Z := amap2 x86_maxps 8 X Y.
Definition avx_max128_list (X Y : list Z) : list Z := amap2 x86_maxps 4 X Y.
(* _mm_max_ss(A, B): lane 0 = maxps(A0, B0); lanes 1..3 from A *)
Definition avx_max_ss_list (A B : list Z) : list Z :=
  vgen 4 (fun j => if j =? 0 then x86_maxps (Znth 0 A 0) (Znth 0 B 0) else Znth j A 0).

(* ---- width changes and shuffles ---- *)
(* _mm256_castps256_ps128 / _mm256_extractf128_ps(.,1): low / high 128 bits *)
Definition avx_cast256_128_list (X : list Z) : list Z := vgen 4 (fun j => Znth j X 0).
Definition avx_extractf128_hi_list (X : list Z) : list Z := vgen 4 (fun j => Znth (j + 4) X 0).
(* _mm_movehl_ps(A, B) = [B2, B3, A2, A3] *)
Definition avx_movehl_list (A B : list Z) : list Z :=
  vgen 4 (fun j => if j <? 2 then Znth (j + 2) B 0 else Znth j A 0).
(* _mm_movehdup_ps(A) = [A1, A1, A3, A3] *)
Definition avx_movehdup_list (A : list Z) : list Z := vgen 4 (fun j => Znth (2 * (j / 2) + 1) A 0).
(* _mm_cvtss_f32(A) = lane 0 (bit pattern of the returned float) *)
Definition avx_cvtss_bits (A : list Z) : Z := Znth 0 A 0.

(* xnn_reduce_max_f32 (f32-avx-base.h / f32-avx.h): the exact instruction chain of the original function *)
Definition avx_reduce_list (V : list Z) : Z :=
  let a128 := avx_max128_list (avx_cast256_128_list V) (avx_extractf128_hi_list V) in
  let t1 := avx_max128_list a128 (avx_movehl_list a128 a128) in
  avx_cvtss_bits (avx_max_ss_list t1 (avx_movehdup_list t1)).

(* load_tail_reduce_minmax_f32 (f32-rminmax simd.c.in): after k elements of the tail, vmax = max(vmax, set1(L[idx+t])) in order *)
Fixpoint avx_tail_vec_n (V : list Z) (L : list fp32) (idx : Z) (k : nat) : list Z :=
  match k with
  | O => V
  | S k' => avx_max256_list (avx_tail_vec_n V L idx k') (avx_set1_list (Znth (idx + Z.of_nat k') L fz))
  end.
Definition avx_tail_vec (V : list Z) (L : list fp32) (idx k : Z) : list Z := avx_tail_vec_n V L idx (Z.to_nat k).
Definition avx_tail_red (V : list Z) (L : list fp32) (idx k : Z) : Z := avx_reduce_list (avx_tail_vec V L idx k).

Lemma Zlength_avx_loadu_ps_list : forall L idx, Zlength (avx_loadu_ps_list L idx) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_set1_list : forall s, Zlength (avx_set1_list s) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_max256_list : forall X Y, Zlength (avx_max256_list X Y) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_max128_list : forall X Y, Zlength (avx_max128_list X Y) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_max_ss_list : forall X Y, Zlength (avx_max_ss_list X Y) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_cast256_128_list : forall X, Zlength (avx_cast256_128_list X) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_extractf128_hi_list : forall X, Zlength (avx_extractf128_hi_list X) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_movehl_list : forall X Y, Zlength (avx_movehl_list X Y) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_avx_movehdup_list : forall X, Zlength (avx_movehdup_list X) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.

Lemma Znth_avx_max256_list : forall X Y j, 0 <= j < 8 -> Znth j (avx_max256_list X Y) 0 = x86_maxps (Znth j X 0) (Znth j Y 0).
Proof. intros. unfold avx_max256_list, amap2. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_avx_set1_list : forall s j, 0 <= j < 8 -> Znth j (avx_set1_list s) 0 = bits32 s.
Proof. intros. unfold avx_set1_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_avx_loadu_ps_list : forall L idx j, 0 <= j < 8 -> Znth j (avx_loadu_ps_list L idx) 0 = bits32 (Znth (idx + j) L fz).
Proof. intros. unfold avx_loadu_ps_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma Zlength_avx_tail_vec_n : forall V L idx k, Zlength V = 8 -> Zlength (avx_tail_vec_n V L idx k) = 8.
Proof. intros V L idx k H. induction k; simpl; [exact H | apply Zlength_avx_max256_list]. Qed.
Lemma Zlength_avx_tail_vec : forall V L idx k, Zlength V = 8 -> Zlength (avx_tail_vec V L idx k) = 8.
Proof. intros. apply Zlength_avx_tail_vec_n. exact H. Qed.
Lemma avx_tail_vec_S : forall V L idx k, 0 <= k ->
  avx_tail_vec V L idx (k + 1) = avx_max256_list (avx_tail_vec V L idx k) (avx_set1_list (Znth (idx + k) L fz)).
Proof.
  intros. unfold avx_tail_vec. rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. simpl.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma avx_tail_vec_0 : forall V L idx, avx_tail_vec V L idx 0 = V.
Proof. reflexivity. Qed.
