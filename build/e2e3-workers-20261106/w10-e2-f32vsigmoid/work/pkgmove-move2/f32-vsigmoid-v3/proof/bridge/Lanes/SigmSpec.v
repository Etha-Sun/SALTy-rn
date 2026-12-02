(* Whole-array specifications of the f32-vsigmoid kernels: elementwise application of the lane functions. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase SigmoidLanes.

Definition sigm_rvv (A : list fp32) : list fp32 := map rvv_lane A.
Definition sigm_avx (A : list fp32) : list fp32 := map avx_lane A.

Lemma sigm_avx_eq_rvv : forall A, sigm_avx A = sigm_rvv A.
Proof.
  intros A. unfold sigm_avx, sigm_rvv. apply map_ext. intros x. apply avx_lane_eq_rvv_lane.
Qed.
