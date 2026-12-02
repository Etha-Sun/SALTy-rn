(* Whole-lane function of the RVV kernel xnn_f32_qs8_vcvt_ukernel__rvv_u2v, composed from the per-lane intrinsic
   functions of RvvLanes.v in the order of the kernel text:
     y = x*scale; y = fmax(y, lo); y = fmin(y, hi); i = cvt_x_f(y); i = i + zp; i16 = narrow(i); i8 = narrow(i16); store.
   lo = (float)(-128 - zp), hi = (float)(127 - zp) are exact binary32 values for every int16 zp.
   The list function is what the kernel contract proves (cvt_rvv_list zp sc A = map (cvt_rvv_lane zp sc) A). *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase RvvLanes.
Local Open Scope Z_scope.

Definition fbits_eq (a b : fp32) : Prop := bits32 a = bits32 b.

Definition cvt_lo (zp : Z) : fp32 := Z_to_fp32 (-128 - zp).
Definition cvt_hi (zp : Z) : fp32 := Z_to_fp32 (127 - zp).

Definition cvt_rvv_lane (zp : Z) (sc x : fp32) : Z :=
  rvv_vse8 (rvv_vncvt8 (rvv_vncvt16 (rvv_vadd_vx
    (rvv_vfcvt_x_f (rvv_vfmin_vf (rvv_vfmax_vf (rvv_vfmul_vf x sc) (cvt_lo zp)) (cvt_hi zp))) zp))).

Definition cvt_rvv_list (zp : Z) (sc : fp32) (A : list fp32) : list Z := map (cvt_rvv_lane zp sc) A.

Lemma fbits_eq_eq : forall a b, fbits_eq a b -> a = b.
Proof.
  intros a b H. unfold fbits_eq in H.
  rewrite <- (of32_bits32 a), <- (of32_bits32 b), H. reflexivity.
Qed.
