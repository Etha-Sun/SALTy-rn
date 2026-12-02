(* Counterexamples: f32-qs8-vcvt NEONv8 (A) vs RVV u2v (B), unmodified XNNPACK 867d5a34 kernels.
   Both kernels are modelled by the whole-lane functions cvt_neon_lane / cvt_rvv_lane (proof/bridge/lanes).
   The two examples are the minimal ones found by the exhaustive / whole-kernel differential (difftest/, QEMU),
   and each is re-checked against the real kernels (qemu) by proof/check.py (gate G7).
   CEX-1 (NaN product): x*scale = NaN  -> NEON gives clamp8(zp) (vcvtn(NaN)=0), RVV gives -128 (NaN loses in vfmax/vfmin
                         to the lower bound, so the lane saturates to INT8_MIN).
   CEX-2 (zero point outside [-32640,32640], also outside int8): NEON saturates the 32->16-bit narrowing before adding zp,
                         RVV clamps in float before the conversion; they differ for huge |x*scale|.
   The positive result (neon_eq_rvv in NeonBridge.v) shows these are the only two failure classes. *)
From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase FpCompute CvtOps RvvLanes NeonLanes RvvSpec NeonBridge.
Local Open Scope Z_scope.

(* scale = 1.0f (0x3f800000), x = quiet NaN (0x7fc00000), zp = 0 *)
Definition cex1_scale : fp32 := of32 1065353216.
Definition cex1_x : fp32 := of32 2143289344.
Definition cex1_zp : Z := 0.

Lemma cex1_nan : isnan (fp32_mul cex1_x cex1_scale) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem cex1_neon : cvt_neon_lane cex1_zp cex1_scale cex1_x = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem cex1_rvv : cvt_rvv_lane cex1_zp cex1_scale cex1_x = -128.
Proof. apply rvv_lane_nan; [unfold cex1_zp; lia | exact cex1_nan]. Qed.

Theorem cex1_differ : cvt_neon_lane cex1_zp cex1_scale cex1_x <> cvt_rvv_lane cex1_zp cex1_scale cex1_x.
Proof. rewrite cex1_neon, cex1_rvv. discriminate. Qed.

(* scale = 1.0f, x = -65536.0f (0xc7800000), zp = 32641 *)
Definition cex2_scale : fp32 := of32 1065353216.
Definition cex2_x : fp32 := of32 3347054592.
Definition cex2_zp : Z := 32641.

Lemma cex2_nonnan : isnan (fp32_mul cex2_x cex2_scale) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma cex2_vcvtn : neon_vcvtnq_s32_f32 (fp32_mul cex2_x cex2_scale) = -65536.
Proof. vm_compute. reflexivity. Qed.

Theorem cex2_neon : cvt_neon_lane cex2_zp cex2_scale cex2_x = -127.
Proof. vm_compute. reflexivity. Qed.

Theorem cex2_rvv : cvt_rvv_lane cex2_zp cex2_scale cex2_x = -128.
Proof.
  rewrite rvv_lane_formula by (try exact cex2_nonnan; unfold cex2_zp; lia).
  rewrite cex2_vcvtn. unfold cex2_zp, sat. reflexivity.
Qed.

Theorem cex2_differ : cvt_neon_lane cex2_zp cex2_scale cex2_x <> cvt_rvv_lane cex2_zp cex2_scale cex2_x.
Proof. rewrite cex2_neon, cex2_rvv. discriminate. Qed.

(* the global statement: the lane functions are not extensionally equal on the unconstrained domain *)
Theorem not_equivalent_unconstrained :
  ~ (forall zp sc x, -32768 <= zp <= 32767 -> cvt_neon_lane zp sc x = cvt_rvv_lane zp sc x).
Proof.
  intros H. apply cex1_differ. apply H. unfold cex1_zp. lia.
Qed.

(* even with an int8 zero point (the XNNPACK-reachable range), NaN products separate the kernels *)
Theorem not_equivalent_int8_zp :
  ~ (forall zp sc x, -128 <= zp <= 127 -> cvt_neon_lane zp sc x = cvt_rvv_lane zp sc x).
Proof.
  intros H. apply cex1_differ. apply H. unfold cex1_zp. lia.
Qed.

(* without NaN products, a wide zero point still separates them *)
Theorem not_equivalent_wide_zp_nonnan :
  ~ (forall zp sc x, -32768 <= zp <= 32767 -> isnan (fp32_mul x sc) = false ->
       cvt_neon_lane zp sc x = cvt_rvv_lane zp sc x).
Proof.
  intros H. apply cex2_differ. apply H; [unfold cex2_zp; lia | exact cex2_nonnan].
Qed.
