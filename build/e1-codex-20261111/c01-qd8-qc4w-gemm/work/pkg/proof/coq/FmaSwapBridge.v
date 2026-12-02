From Coq Require Import ZArith Bool Lia.
Require Import VektoRvv.RvvModel NeonLib.NeonLib Observation FmaBridge FmaNanBridge.
Module N := NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.
Local Open Scope Z_scope.
Lemma neon_fma_comm_nonnan : forall a x y,
 N.isnan a=false ->N.isnan x=false ->N.isnan y=false ->
 N.nl_fma a y x=N.nl_fma a x y.
Proof.
 intros a x y Na Nx Ny.
 unfold N.nl_fma,N.issnan. rewrite Na,Nx,Ny. cbn [andb].
 assert (Ebad:(N.isinf y && N.iszero x || N.iszero y && N.isinf x)%bool =
              (N.isinf x && N.iszero y || N.iszero x && N.isinf y)%bool).
 { destruct (N.isinf x),(N.isinf y),(N.iszero x),(N.iszero y);reflexivity. }
 rewrite Ebad,(Bool.orb_comm (N.isinf y) (N.isinf x)),(Bool.xorb_comm (N.fsgn y) (N.fsgn x)).
 destruct (N.isinf x && N.iszero y || N.iszero x && N.isinf y)%bool;[reflexivity|].
 destruct (N.isinf x || N.isinf y)%bool;[reflexivity|].
 destruct (N.isinf a);[reflexivity|].
 destruct (N.fin_me x) as [mx ex];destruct (N.fin_me y) as [my ey];destruct (N.fin_me a) as [ma ea].
 rewrite (Z.mul_comm my mx),(Z.add_comm ey ex),(Bool.orb_comm (N.iszero y) (N.iszero x)). reflexivity.
Qed.
Theorem neon_fma_swapped_rvv : forall a x y,
 0<=a<4294967296 ->0<=x<4294967296 ->0<=y<4294967296 ->
 lane_related (N.nl_fma a y x) (R.rv_ffma x y a).
Proof.
 intros a x y Ha Hx Hy.
 destruct (N.isnan a) eqn:Na.
 { right;split;[apply neon_fma_nan|apply rvv_fma_nan];intuition lia. }
 destruct (N.isnan x) eqn:Nx.
 { right;split;[apply neon_fma_nan|apply rvv_fma_nan];intuition lia. }
 destruct (N.isnan y) eqn:Ny.
 { right;split;[apply neon_fma_nan|apply rvv_fma_nan];intuition lia. }
 rewrite neon_fma_comm_nonnan by assumption. apply neon_fma_rvv;assumption.
Qed.
Print Assumptions neon_fma_swapped_rvv.
