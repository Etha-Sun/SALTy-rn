(* Faithfulness evidence (NOT proof of the instructions): each named lane function agrees with the hardware
   (AVX: gcc -mavx on this host) / qemu-riscv64 (7.2 and 11.1.3, VLEN 128/256/512, outputs byte-identical) on the
   recorded cases.  Arithmetic ops: result bits equal, or both NaN (the model has one canonical NaN).
   Bitwise / compare / merge / shift / cast ops: exact bit equality, including NaN inputs. *)
From Coq Require Import ZArith List Bool.
Import ListNotations.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase AvxLanes RvvLanes DiffData.
Local Open Scope Z_scope.

Definition nan_bits (z : Z) : bool :=
  andb (Z.eqb (Z.land z 2139095040) 2139095040) (negb (Z.eqb (Z.land z 8388607) 0)).
Definition ok_arith (m : fp32) (r : Z) : bool :=
  if nan_bits r then nan_bits (bits32 m) else Z.eqb (bits32 m) r.

Definition chk_add_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (avx_add_ps (of32 a) (of32 b)) r.
Lemma ok_add_ps : forallb chk_add_ps data_add_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_sub_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (avx_sub_ps (of32 a) (of32 b)) r.
Lemma ok_sub_ps : forallb chk_sub_ps data_sub_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_mul_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (avx_mul_ps (of32 a) (of32 b)) r.
Lemma ok_mul_ps : forallb chk_mul_ps data_mul_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_div_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (avx_div_ps (of32 a) (of32 b)) r.
Lemma ok_div_ps : forallb chk_div_ps data_div_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_or_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_or_ps (of32 a) (of32 b))) r.
Lemma ok_or_ps : forallb chk_or_ps data_or_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_andnot_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_andnot_ps (of32 a) (of32 b))) r.
Lemma ok_andnot_ps : forallb chk_andnot_ps data_andnot_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_cmp_lt_os (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_cmp_lt_os (of32 a) (of32 b))) r.
Lemma ok_cmp_lt_os : forallb chk_cmp_lt_os data_cmp_lt_os = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_blendv_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_blendv_ps (of32 a) (of32 b) (of32 c))) r.
Lemma ok_blendv_ps : forallb chk_blendv_ps data_blendv_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_slli_epi32 (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (avx_slli_epi32 a b) r.
Lemma ok_slli_epi32 : forallb chk_slli_epi32 data_slli_epi32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_castps_si (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (avx_castps_si (of32 a)) r.
Lemma ok_castps_si : forallb chk_castps_si data_castps_si = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_castsi_ps (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_castsi_ps a)) r.
Lemma ok_castsi_ps : forallb chk_castsi_ps data_castsi_ps = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vs_pipe (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (avx_castsi_ps (avx_slli_epi32 (avx_castps_si (of32 a)) 23))) r.
Lemma ok_vs_pipe : forallb chk_vs_pipe data_vs_pipe = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfadd_vv (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfadd_vv (of32 a) (of32 b)) r.
Lemma ok_vfadd_vv : forallb chk_vfadd_vv data_vfadd_vv = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfmul_vv (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfmul_vv (of32 a) (of32 b)) r.
Lemma ok_vfmul_vv : forallb chk_vfmul_vv data_vfmul_vv = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfdiv_vv (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfdiv_vv (of32 a) (of32 b)) r.
Lemma ok_vfdiv_vv : forallb chk_vfdiv_vv data_vfdiv_vv = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfadd_vf (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfadd_vf (of32 a) (of32 b)) r.
Lemma ok_vfadd_vf : forallb chk_vfadd_vf data_vfadd_vf = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfsub_vf (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfsub_vf (of32 a) (of32 b)) r.
Lemma ok_vfsub_vf : forallb chk_vfsub_vf data_vfsub_vf = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfrsub_vf (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfrsub_vf (of32 a) (of32 b)) r.
Lemma ok_vfrsub_vf : forallb chk_vfrsub_vf data_vfrsub_vf = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfmul_vf (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in ok_arith (rvv_vfmul_vf (of32 a) (of32 b)) r.
Lemma ok_vfmul_vf : forallb chk_vfmul_vf data_vfmul_vf = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vmflt_vf (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (if rvv_vmflt_vf (of32 a) (of32 b) then 1 else 0) r.
Lemma ok_vmflt_vf : forallb chk_vmflt_vf data_vmflt_vf = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vor_vx (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (rvv_vor_vx a b) r.
Lemma ok_vor_vx : forallb chk_vor_vx data_vor_vx = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vsll_vx (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (rvv_vsll_vx a b) r.
Lemma ok_vsll_vx : forallb chk_vsll_vx data_vsll_vx = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vmslt_vx (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (if rvv_vmslt_vx a (s32 b) then 1 else 0) r.
Lemma ok_vmslt_vx : forallb chk_vmslt_vx data_vmslt_vx = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vfmerge_vfm (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (rvv_vfmerge_vfm (of32 a) (of32 b) (Z.eqb c 1))) r.
Lemma ok_vfmerge_vfm : forallb chk_vfmerge_vfm data_vfmerge_vfm = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_vmerge_vvm (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (rvv_vmerge_vvm (of32 a) (of32 b) (Z.eqb c 1))) r.
Lemma ok_vmerge_vvm : forallb chk_vmerge_vvm data_vmerge_vvm = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_reinterpret_f32_u32 (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (rvv_reinterpret_f32_u32 (of32 a)) r.
Lemma ok_reinterpret_f32_u32 : forallb chk_reinterpret_f32_u32 data_reinterpret_f32_u32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_reinterpret_u32_f32 (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (bits32 (rvv_reinterpret_u32_f32 a)) r.
Lemma ok_reinterpret_u32_f32 : forallb chk_reinterpret_u32_f32 data_reinterpret_u32_f32 = true.
Proof. vm_compute. reflexivity. Qed.

Definition chk_reinterpret_f32_i32 (t : Z * Z * Z * Z) : bool :=
  let '(a, b, c, r) := t in Z.eqb (rvv_reinterpret_f32_i32 (of32 a)) r.
Lemma ok_reinterpret_f32_i32 : forallb chk_reinterpret_f32_i32 data_reinterpret_f32_i32 = true.
Proof. vm_compute. reflexivity. Qed.

