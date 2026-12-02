(* x86 (SSE4.1/AVX2) intrinsic contract library, list level: one named Coq function per intrinsic, whole register.
   A __m256 / __m256i / __m128i value is a list of 8 / 8 / 4 32-bit lanes, each an unsigned Z in [0, 2^32)
   (the array field `unsigned int s[N]` of the QCP model); float lanes are their bit patterns.
   Each *_list function applies one named lane function of X86Lanes.v to every lane (xs = lane as signed 32-bit,
   xu = result as unsigned lane); data-movement lanes are plain Znth copies.
   Faithfulness of every *_list function: differential test against the real instruction (difftest/x86/run.py,
   gcc -mavx2 -msse4.1 on this host).  Not a proof about the CPU. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluCore.
From X86Contracts Require Import X86Lanes.
Import ListNotations.
Local Open Scope Z_scope.

Definition xs (z : Z) : Z := wrap32 z.
Definition xu (z : Z) : Z := z mod 4294967296.

Definition agen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).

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

Definition amap1 (f : Z -> Z) (n : Z) (X : list Z) : list Z := agen n (fun j => xu (f (xs (Znth j X 0)))).
Definition amap2 (f : Z -> Z -> Z) (n : Z) (X Y : list Z) : list Z :=
  agen n (fun j => xu (f (xs (Znth j X 0)) (xs (Znth j Y 0)))).
Definition amap3 (f : Z -> Z -> Z -> Z) (n : Z) (X Y M : list Z) : list Z :=
  agen n (fun j => xu (f (xs (Znth j X 0)) (xs (Znth j Y 0)) (xs (Znth j M 0)))).

(* ---- 256-bit integer / float lane-wise ---- *)
Definition x86_sub_epi32_list (X Y : list Z) : list Z := amap2 x86_sub_epi32 8 X Y.
Definition x86_mullo_epi32_list (X Y : list Z) : list Z := amap2 x86_mullo_epi32 8 X Y.
Definition x86_cmpgt_epi32_list (X Y : list Z) : list Z := amap2 x86_cmpgt_epi32 8 X Y.
Definition x86_blendv_epi8_list (X Y M : list Z) : list Z := amap3 x86_blendv_epi8 8 X Y M.
Definition x86_blendv_ps_list (X Y M : list Z) : list Z := amap3 x86_blendv_ps 8 X Y M.
Definition x86_cvtepi32_ps_list (X : list Z) : list Z := amap1 x86_cvtepi32_ps 8 X.
Definition x86_mul_ps_list (X Y : list Z) : list Z := amap2 x86_mul_ps 8 X Y.
Definition x86_add_ps_list (X Y : list Z) : list Z := amap2 x86_add_ps 8 X Y.
Definition x86_min_ps_list (X Y : list Z) : list Z := amap2 x86_min_ps 8 X Y.
Definition x86_max_ps_list (X Y : list Z) : list Z := amap2 x86_max_ps 8 X Y.

(* ---- constants and bit casts ---- *)
Definition x86_set1_epi32_list (v : Z) : list Z := agen 8 (fun _ => xu v).
Definition x86_set1_ps_list (v : fp32) : list Z := agen 8 (fun _ => xu (x86_set1_ps v)).
Definition x86_setzero_list : list Z := agen 8 (fun _ => 0).
Definition x86_cast256_list (X : list Z) : list Z := agen 8 (fun j => Znth j X 0).

(* ---- width changes ---- *)
Definition x86_castsi256_si128_list (X : list Z) : list Z := agen 4 (fun j => Znth j X 0).
Definition x86_extracti128_list (X : list Z) (imm : Z) : list Z := agen 4 (fun j => Znth (j + 4 * imm) X 0).
(* pmovsxbd (vpmovsxbd ymm, xmm): lane j = signed byte j (j = 0..7) of the source register *)
Definition x86_cvtepi8_epi32_list (X : list Z) : list Z :=
  agen 8 (fun j => xu (x86_cvtepi8_epi32 (xs (Znth (j / 4) X 0)) (j mod 4))).

(* ---- 128-bit integer ---- *)
Definition x86_packs_epi32_list (X Y : list Z) : list Z :=
  agen 4 (fun j => xu (if j <? 2 then x86_packs_epi32 (xs (Znth (2 * j) X 0)) (xs (Znth (2 * j + 1) X 0))
                       else x86_packs_epi32 (xs (Znth (2 * j - 4) Y 0)) (xs (Znth (2 * j - 3) Y 0)))).
Definition x86_packs_epi16_list (X Y : list Z) : list Z :=
  agen 4 (fun j => xu (if j <? 2 then x86_packs_epi16 (xs (Znth (2 * j) X 0)) (xs (Znth (2 * j + 1) X 0))
                       else x86_packs_epi16 (xs (Znth (2 * j - 4) Y 0)) (xs (Znth (2 * j - 3) Y 0)))).
Definition x86_srli_epi64_list (X : list Z) (imm : Z) : list Z :=
  agen 4 (fun j => xu (if Z.even j then x86_srli_epi64_lo imm (xs (Znth j X 0)) (xs (Znth (j + 1) X 0))
                       else x86_srli_epi64_hi imm (xs (Znth (j - 1) X 0)) (xs (Znth j X 0)))).
Definition x86_srli_epi32_list (X : list Z) (imm : Z) : list Z := agen 4 (fun j => xu (x86_srli_epi32 imm (xs (Znth j X 0)))).
Definition x86_extract_epi8_val (X : list Z) (imm : Z) : Z :=
  x86_extract_epi8 imm (xs (Znth 0 X 0)) (xs (Znth 1 X 0)) (xs (Znth 2 X 0)) (xs (Znth 3 X 0)).

(* ---- memory (signed char array) <-> register ---- *)
Definition x86_loadu_si64_list (A : list Z) : list Z :=
  agen 4 (fun j => if j <? 2 then xu (x86_le32 (Znth (4 * j) A 0) (Znth (4 * j + 1) A 0) (Znth (4 * j + 2) A 0) (Znth (4 * j + 3) A 0)) else 0).
Definition x86_loadu_si128_list (A : list Z) : list Z :=
  agen 4 (fun j => xu (x86_le32 (Znth (4 * j) A 0) (Znth (4 * j + 1) A 0) (Znth (4 * j + 2) A 0) (Znth (4 * j + 3) A 0))).
Definition x86_storeu_si64_list (V : list Z) : list Z := x86_st64 (xs (Znth 0 V 0)) (xs (Znth 1 V 0)).
Definition x86_storeu_si32_list (V : list Z) : list Z := x86_st32 (xs (Znth 0 V 0)).
Definition x86_storeu_si16_list (V : list Z) : list Z := x86_st16 (xs (Znth 0 V 0)).

(* ---- lengths ---- *)
Lemma Zlength_x86_sub_epi32_list : forall X Y, Zlength (x86_sub_epi32_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mullo_epi32_list : forall X Y, Zlength (x86_mullo_epi32_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_cmpgt_epi32_list : forall X Y, Zlength (x86_cmpgt_epi32_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_blendv_epi8_list : forall X Y M, Zlength (x86_blendv_epi8_list X Y M) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_blendv_ps_list : forall X Y M, Zlength (x86_blendv_ps_list X Y M) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_cvtepi32_ps_list : forall X, Zlength (x86_cvtepi32_ps_list X) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_mul_ps_list : forall X Y, Zlength (x86_mul_ps_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_add_ps_list : forall X Y, Zlength (x86_add_ps_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_min_ps_list : forall X Y, Zlength (x86_min_ps_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_max_ps_list : forall X Y, Zlength (x86_max_ps_list X Y) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_set1_epi32_list : forall v, Zlength (x86_set1_epi32_list v) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_set1_ps_list : forall v, Zlength (x86_set1_ps_list v) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_setzero_list : Zlength x86_setzero_list = 8. Proof. apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_cast256_list : forall X, Zlength (x86_cast256_list X) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_castsi256_si128_list : forall X, Zlength (x86_castsi256_si128_list X) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_extracti128_list : forall X i, Zlength (x86_extracti128_list X i) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_cvtepi8_epi32_list : forall X, Zlength (x86_cvtepi8_epi32_list X) = 8. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_packs_epi32_list : forall X Y, Zlength (x86_packs_epi32_list X Y) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_packs_epi16_list : forall X Y, Zlength (x86_packs_epi16_list X Y) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_srli_epi64_list : forall X i, Zlength (x86_srli_epi64_list X i) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_srli_epi32_list : forall X i, Zlength (x86_srli_epi32_list X i) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_loadu_si64_list : forall A, Zlength (x86_loadu_si64_list A) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_loadu_si128_list : forall A, Zlength (x86_loadu_si128_list A) = 4. Proof. intros; apply Zlength_agen; lia. Qed.
Lemma Zlength_x86_storeu_si64_list : forall V, Zlength (x86_storeu_si64_list V) = 8. Proof. intros; reflexivity. Qed.
Lemma Zlength_x86_storeu_si32_list : forall V, Zlength (x86_storeu_si32_list V) = 4. Proof. intros; reflexivity. Qed.
Lemma Zlength_x86_storeu_si16_list : forall V, Zlength (x86_storeu_si16_list V) = 2. Proof. intros; reflexivity. Qed.
