From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import Observation FloatBridge ClassifyBridge.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.
Theorem infinite_fma_bridge : forall a x y,
 0<=a<4294967296 ->0<=x<4294967296 ->0<=y<4294967296 ->
 N.isnan a=false ->N.isnan x=false ->N.isnan y=false ->
 (N.isinf a=true \/ N.isinf x=true \/ N.isinf y=true) ->
 lane_related (N.nl_fma a x y) (R.rv_ffma x y a).
Proof.
 intros a x y Ha Hx Hy Na Nx Ny Hi.
 pose proof (decode_classification a Ha) as [Ca [Ia [Za Sa]]].
 pose proof (decode_classification x Hx) as [Cx [Ix [Zx Sx]]].
 pose proof (decode_classification y Hy) as [Cy [Iy [Zy Sy]]].
 specialize (Sa Na);specialize (Sx Nx);specialize (Sy Ny).
 unfold N.nl_fma,N.issnan. rewrite Na,Nx,Ny.
 cbn [andb]. rewrite Ia,Ix,Iy,Za,Zx,Zy,Sa,Sx,Sy.
 unfold R.rv_ffma,lane_related. rewrite RN.of32_bits32.
 remember (R.of32 a) as fa eqn:Ea.
 remember (R.of32 x) as fx eqn:Ex.
 remember (R.of32 y) as fy eqn:Ey.
 rewrite Ca in Na;rewrite Cx in Nx;rewrite Cy in Ny.
 rewrite Ia,Ix,Iy in Hi.
 destruct fa as [sa|sa|sa pla Hpa|sa ma ea Hma];
 destruct fx as [sx|sx|sx plx Hpx|sx mx ex Hmx];
 destruct fy as [sy|sy|sy ply Hpy|sy my ey Hmy];
 cbn [Binary.is_nan float_isinf float_iszero Binary.Bsign] in *;
 try discriminate;try (intuition discriminate).
 all: try rewrite <-Ea.
 all: destruct sa,sx,sy;cbn [andb orb xorb negb Bool.eqb Binary.Bfma].
 all: try rewrite <-Ea.
 all: try (left;reflexivity).
 all: right;split;reflexivity.
Qed.
Print Assumptions infinite_fma_bridge.
