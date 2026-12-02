(* Faithfulness evidence (NOT proof of the instructions) for the list-level (whole-register) functions of AvxLists.v:
   each agrees with the real AVX intrinsic (gcc -mavx on this host, difftest/avx_lists.c) on the recorded cases.
   Arithmetic ops: result bits equal, or both NaN (the model has one canonical NaN).  Everything else: exact.
   maskload_prefix runs with only k readable floats at the end of an inaccessible page (masked-out lanes do not fault);
   store ops: the lanes beyond the stored ones keep the sentinel. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase AvxLanes AvxLists DiffListData.
Local Open Scope Z_scope.

Definition leqb (x y : list Z) : bool := if list_eq_dec Z.eq_dec x y then true else false.
Definition lnan_bits (z : Z) : bool :=
  andb (Z.eqb (Z.land z 2139095040) 2139095040) (negb (Z.eqb (Z.land z 8388607) 0)).
Definition lane_ok_arith (m r : Z) : bool := if lnan_bits r then lnan_bits m else Z.eqb m r.
Definition list_ok_arith (m r : list Z) : bool :=
  andb (Nat.eqb (length m) (length r)) (forallb (fun p => lane_ok_arith (fst p) (snd p)) (combine m r)).

Definition lchk_add_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in list_ok_arith (avx_add_list a b) r.
Lemma lok_add_list : forallb lchk_add_list ldata_add_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_sub_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in list_ok_arith (avx_sub_list a b) r.
Lemma lok_sub_list : forallb lchk_sub_list ldata_sub_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_mul_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in list_ok_arith (avx_mul_list a b) r.
Lemma lok_mul_list : forallb lchk_mul_list ldata_mul_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_div_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in list_ok_arith (avx_div_list a b) r.
Lemma lok_div_list : forallb lchk_div_list ldata_div_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_or_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_or_list a b) r.
Lemma lok_or_list : forallb lchk_or_list ldata_or_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_andnot_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_andnot_list a b) r.
Lemma lok_andnot_list : forallb lchk_andnot_list ldata_andnot_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_cmp_lt_os_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_cmp_lt_os_list a b) r.
Lemma lok_cmp_lt_os_list : forallb lchk_cmp_lt_os_list ldata_cmp_lt_os_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_insertf128_hi_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_insertf128_hi_list a (avx_cast256_128_list b)) r.
Lemma lok_insertf128_hi_list : forallb lchk_insertf128_hi_list ldata_insertf128_hi_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_blendv_list (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_blendv_list a b c) r.
Lemma lok_blendv_list : forallb lchk_blendv_list ldata_blendv_list = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_loadu256 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_loadu256_list (map of32 a)) r.
Lemma lok_loadu256 : forallb lchk_loadu256 ldata_loadu256 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_set1 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_set1_list (of32 (hd 0 a))) r.
Lemma lok_set1 : forallb lchk_set1 ldata_set1 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_cast256_128 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_cast256_128_list a) r.
Lemma lok_cast256_128 : forallb lchk_cast256_128 ldata_cast256_128 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_extractf128_hi (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_extractf128_hi_list a) r.
Lemma lok_extractf128_hi : forallb lchk_extractf128_hi ldata_extractf128_hi = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_cast128_256_lo (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_cast128_256_lo_list a) r.
Lemma lok_cast128_256_lo : forallb lchk_cast128_256_lo ldata_cast128_256_lo = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_cast_roundtrip (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_castsi128_ps_list (avx_castps_si128_list a)) r && leqb r a.
Lemma lok_cast_roundtrip : forallb lchk_cast_roundtrip ldata_cast_roundtrip = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_castps_si128 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_castps_si128_list a) r.
Lemma lok_castps_si128 : forallb lchk_castps_si128 ldata_castps_si128 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_castsi128_ps (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_castsi128_ps_list a) r.
Lemma lok_castsi128_ps : forallb lchk_castsi128_ps ldata_castsi128_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_slli128_23 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_slli128_list a 23) r.
Lemma lok_slli128_23 : forallb lchk_slli128_23 ldata_slli128_23 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_movehl (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_movehl_list a b) r.
Lemma lok_movehl : forallb lchk_movehl ldata_movehl = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_storeu256 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (map bits32 (avx_storeu256_list a)) r.
Lemma lok_storeu256 : forallb lchk_storeu256 ldata_storeu256 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_storeu128 (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (map bits32 (avx_storeu128_list a) ++ repeat 3735928559 4) r.
Lemma lok_storeu128 : forallb lchk_storeu128 ldata_storeu128 = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_storel_pi (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (map bits32 (avx_storel_pi_list a) ++ repeat 3735928559 6) r.
Lemma lok_storel_pi : forallb lchk_storel_pi ldata_storel_pi = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_store_ss (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (map bits32 (avx_store_ss_list a) ++ repeat 3735928559 7) r.
Lemma lok_store_ss : forallb lchk_store_ss ldata_store_ss = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_loadu_si256_table (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (map (fun z => z mod M32) avx_mask_table) a && leqb (avx_loadu_i256_list (map s32 a) (hd 0 b)) r.
Lemma lok_loadu_si256_table : forallb lchk_loadu_si256_table ldata_loadu_si256_table = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_loadu_si256_rand (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_loadu_i256_list (map s32 a) (hd 0 b)) r.
Lemma lok_loadu_si256_rand : forallb lchk_loadu_si256_rand ldata_loadu_si256_rand = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_maskload_rand (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb (avx_maskload_list a (map of32 b)) r.
Lemma lok_maskload_rand : forallb lchk_maskload_rand ldata_maskload_rand = true.
Proof. vm_compute. reflexivity. Qed.

Definition lchk_maskload_prefix (t : list Z * list Z * list Z * list Z) : bool :=
  let '(a, b, c, r) := t in leqb a (avx_prefix_mask_list (hd 0 c)) && leqb (avx_maskload_list a (map of32 b)) r.
Lemma lok_maskload_prefix : forallb lchk_maskload_prefix ldata_maskload_prefix = true.
Proof. vm_compute. reflexivity. Qed.

