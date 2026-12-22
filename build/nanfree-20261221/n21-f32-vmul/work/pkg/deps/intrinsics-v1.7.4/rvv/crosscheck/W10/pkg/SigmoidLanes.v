(* Lane-level equivalence of the AVX source kernel and the RVV target kernel of f32-vsigmoid
   (rr2_p5_div).  Both lane functions transcribe the dataflow of the unrolled kernel bodies,
   operation by operation, using only the named intrinsic lane functions of AvxLanes.v / RvvLanes.v.
   This is a lane-level theorem: it does not (yet) cover the loops, tails, memory accesses,
   or the C-level pointer arithmetic (see REPORT.md). *)
From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase AvxLanes RvvLanes.
Local Open Scope Z_scope.

(* constants: IEEE binary32 bit patterns of the C hex-float literals (cross-checked by difftest/consts) *)
Definition c_sign     : fp32 := of32 2147483648.  (* -0.0f *)
Definition c_magic    : fp32 := of32 1262485631.  (* 0x1.8000FEp23f *)
Definition c_log2e    : fp32 := of32 1069066811.  (* 0x1.715476p0f *)
Definition c_ln2_hi   : fp32 := of32 3207688704.  (* -0x1.62E400p-1f *)
Definition c_ln2_lo   : fp32 := of32 3049242254.  (* -0x1.7F7D1Cp-20f *)
Definition c_c5       : fp32 := of32 1007144910.  (* 0x1.0F9F9Cp-7f *)
Definition c_c4       : fp32 := of32 1026268429.  (* 0x1.573A1Ap-5f *)
Definition c_c3       : fp32 := of32 1042984256.  (* 0x1.555A80p-3f *)
Definition c_c2       : fp32 := of32 1056964323.  (* 0x1.FFFDC6p-2f *)
Definition c_c1       : fp32 := of32 1065353211.  (* 0x1.FFFFF6p-1f *)
Definition c_one      : fp32 := of32 1065353216.  (* 1.0f *)
Definition c_cutoff   : fp32 := of32 3266227279.  (* -0x1.5D589Ep+6f *)
Definition c_zero     : fp32 := of32 0.           (* 0.0f *)

Definition avx_lane (vx : fp32) : fp32 :=
  let vz := avx_or_ps vx c_sign in
  let vn0 := avx_add_ps (avx_mul_ps vz c_log2e) c_magic in
  let vs := avx_castsi_ps (avx_slli_epi32 (avx_castps_si vn0) 23) in
  let vn := avx_sub_ps vn0 c_magic in
  let vt := avx_add_ps (avx_mul_ps vn c_ln2_hi) vz in
  let vt := avx_add_ps (avx_mul_ps vn c_ln2_lo) vt in
  let vp := avx_add_ps (avx_mul_ps c_c5 vt) c_c4 in
  let vp := avx_add_ps (avx_mul_ps vp vt) c_c3 in
  let vp := avx_add_ps (avx_mul_ps vp vt) c_c2 in
  let vp := avx_add_ps (avx_mul_ps vp vt) c_c1 in
  let vt := avx_mul_ps vt vs in
  let ve := avx_add_ps (avx_mul_ps vt vp) vs in
  let vd := avx_add_ps ve c_one in
  let vf := avx_div_ps ve vd in
  let vf := avx_andnot_ps (avx_cmp_lt_os vz c_cutoff) vf in
  avx_blendv_ps (avx_sub_ps c_one vf) vf vx.

Definition rvv_lane (vx : fp32) : fp32 :=
  let vz := rvv_reinterpret_u32_f32 (rvv_vor_vx (rvv_reinterpret_f32_u32 vx) 2147483648) in
  let vn0 := rvv_vfadd_vf (rvv_vfmul_vf vz c_log2e) c_magic in
  let vs := rvv_reinterpret_u32_f32 (rvv_vsll_vx (rvv_reinterpret_f32_u32 vn0) 23) in
  let vn := rvv_vfsub_vf vn0 c_magic in
  let vt := rvv_vfadd_vv (rvv_vfmul_vf vn c_ln2_hi) vz in
  let vt := rvv_vfadd_vv (rvv_vfmul_vf vn c_ln2_lo) vt in
  let vp := rvv_vfadd_vf (rvv_vfmul_vf vt c_c5) c_c4 in
  let vp := rvv_vfadd_vf (rvv_vfmul_vv vp vt) c_c3 in
  let vp := rvv_vfadd_vf (rvv_vfmul_vv vp vt) c_c2 in
  let vp := rvv_vfadd_vf (rvv_vfmul_vv vp vt) c_c1 in
  let vt := rvv_vfmul_vv vt vs in
  let ve := rvv_vfadd_vv (rvv_vfmul_vv vt vp) vs in
  let vd := rvv_vfadd_vf ve c_one in
  let vf := rvv_vfdiv_vv ve vd in
  let vflush := rvv_vmflt_vf vz c_cutoff in
  let vf := rvv_vfmerge_vfm vf c_zero vflush in
  let vneg := rvv_vmslt_vx (rvv_reinterpret_f32_i32 vx) 0 in
  rvv_vmerge_vvm (rvv_vfrsub_vf vf c_one) vf vneg.

Lemma bits_sign : bits32 c_sign = 2147483648.
Proof. unfold c_sign. apply bits32_of32. unfold M32. lia. Qed.

Lemma testbit31_iff : forall z, 0 <= z < M32 -> Z.testbit z 31 = (2147483648 <=? z).
Proof.
  intros z Hz. unfold M32 in Hz.
  assert (Hs : Z.testbit z 31 = Z.testbit (Z.shiftr z 31) 0).
  { rewrite Z.shiftr_spec by lia. reflexivity. }
  rewrite Hs. rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 31) with 2147483648 by reflexivity.
  destruct (Z_lt_ge_dec z 2147483648).
  - rewrite Z.div_small by lia. rewrite (proj2 (Z.leb_gt _ _)) by lia. reflexivity.
  - assert (z / 2147483648 = 1) by (symmetry; apply (Z.div_unique z 2147483648 1 (z - 2147483648)); lia).
    rewrite H. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Lemma andnot_ones : forall b, 0 <= b < M32 -> Z.land (Z.lnot 4294967295) b = 0.
Proof.
  intros b Hb. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite Z.bits_0.
  destruct (Z_lt_ge_dec n 32).
  - assert (Z.testbit 4294967295 n = true).
    { replace 4294967295 with (Z.ones 32) by reflexivity. apply Z.ones_spec_low. lia. }
    rewrite H. reflexivity.
  - assert (Z.testbit b n = false).
    { apply Z.bits_above_log2; [lia|]. unfold M32 in Hb.
      assert (Z.log2 b < 32) by (destruct (Z.eq_dec b 0); [subst; simpl; lia | apply Z.log2_lt_pow2; lia]).
      lia. }
    rewrite H. apply andb_false_r.
Qed.

Lemma andnot_zero : forall b, Z.land (Z.lnot 0) b = b.
Proof. intros b. replace (Z.lnot 0) with (-1) by reflexivity. apply Z.land_m1_l. Qed.

Lemma lem_or : forall vx, avx_or_ps vx c_sign =
  rvv_reinterpret_u32_f32 (rvv_vor_vx (rvv_reinterpret_f32_u32 vx) 2147483648).
Proof. intros vx. unfold avx_or_ps, rvv_vor_vx, rvv_reinterpret_f32_u32, rvv_reinterpret_u32_f32.
  rewrite bits_sign. reflexivity. Qed.

Lemma lem_shift : forall a, avx_castsi_ps (avx_slli_epi32 (avx_castps_si a) 23) =
  rvv_reinterpret_u32_f32 (rvv_vsll_vx (rvv_reinterpret_f32_u32 a) 23).
Proof. intros a. reflexivity. Qed.

Lemma lem_flush : forall vz vf, avx_andnot_ps (avx_cmp_lt_os vz c_cutoff) vf =
  rvv_vfmerge_vfm vf c_zero (rvv_vmflt_vf vz c_cutoff).
Proof.
  intros vz vf. unfold avx_andnot_ps, avx_cmp_lt_os, rvv_vmflt_vf, rvv_vfmerge_vfm.
  destruct (fp32_compare vz c_cutoff) as [[| |]|].
  all: try (unfold of32 at 1; try rewrite andnot_zero; apply of32_bits32).
  all: try (rewrite bits32_of32 by (unfold M32; lia); rewrite andnot_zero; apply of32_bits32).
  all: try (rewrite bits32_of32 by (unfold M32; lia); rewrite andnot_zero; apply of32_bits32).
  all: try (rewrite bits32_of32 by (unfold M32; lia); rewrite andnot_ones by apply bits32_range; reflexivity).
Qed.

Lemma lem_blend : forall a b x, avx_blendv_ps a b x =
  rvv_vmerge_vvm a b (rvv_vmslt_vx (rvv_reinterpret_f32_i32 x) 0).
Proof.
  intros a b x. unfold avx_blendv_ps, rvv_vmerge_vvm, rvv_vmslt_vx, rvv_reinterpret_f32_i32, s32.
  pose proof (bits32_range x) as Hr.
  rewrite (testbit31_iff _ Hr).
  destruct (bits32 x <? 2147483648) eqn:Hl.
  - pose proof Hl as Hl0; apply Z.ltb_lt in Hl0. rewrite (proj2 (Z.leb_gt _ _)) by lia.
    (try rewrite Hl). rewrite (proj2 (Z.ltb_ge (bits32 x) 0)) by lia. reflexivity.
  - pose proof Hl as Hl0; apply Z.ltb_ge in Hl0. rewrite (proj2 (Z.leb_le _ _)) by lia.
    (try rewrite Hl). unfold M32 in *. rewrite (proj2 (Z.ltb_lt (bits32 x - 4294967296) 0)) by lia. reflexivity.
Qed.

Theorem avx_lane_eq_rvv_lane : forall vx, avx_lane vx = rvv_lane vx.
Proof.
  intros vx. unfold avx_lane, rvv_lane. cbv zeta.
  rewrite lem_or, lem_shift, lem_flush, lem_blend.
  unfold avx_add_ps, avx_mul_ps, avx_sub_ps, avx_div_ps, rvv_vfadd_vv, rvv_vfadd_vf, rvv_vfsub_vf,
    rvv_vfrsub_vf, rvv_vfmul_vv, rvv_vfmul_vf, rvv_vfdiv_vv.
  rewrite (fp32_mul_comm c_c5).
  reflexivity.
Qed.

Print Assumptions avx_lane_eq_rvv_lane.
