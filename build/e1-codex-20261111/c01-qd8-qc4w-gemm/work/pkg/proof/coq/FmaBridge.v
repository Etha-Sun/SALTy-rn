From Coq Require Import ZArith Bool Lia.
Require Import VektoRvv.RvvModel NeonLib.NeonLib Observation.
Require Import FmaNanBridge FmaFiniteBridge FmaInfiniteBridge.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.
Local Open Scope Z_scope.
Theorem neon_fma_rvv : forall a x y,
 0<=a<4294967296 ->0<=x<4294967296 ->0<=y<4294967296 ->
 lane_related (N.nl_fma a x y) (R.rv_ffma x y a).
Proof.
 intros a x y Ha Hx Hy.
 destruct (N.isnan a) eqn:Na;[apply fma_nan_bridge;intuition lia|].
 destruct (N.isnan x) eqn:Nx;[apply fma_nan_bridge;intuition lia|].
 destruct (N.isnan y) eqn:Ny;[apply fma_nan_bridge;intuition lia|].
 destruct (N.isinf a) eqn:Ia;[apply infinite_fma_bridge;intuition|].
 destruct (N.isinf x) eqn:Ix;[apply infinite_fma_bridge;intuition|].
 destruct (N.isinf y) eqn:Iy;[apply infinite_fma_bridge;intuition|].
 apply finite_fma_bridge;assumption.
Qed.
Print Assumptions neon_fma_rvv.
