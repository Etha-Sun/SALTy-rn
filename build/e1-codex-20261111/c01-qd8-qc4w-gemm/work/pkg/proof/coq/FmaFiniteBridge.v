From Coq Require Import ZArith Bool Lia Reals.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import Core.Core IEEE754.Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Require Import DecodeBridge NormalizeBridge Observation.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.

Lemma no_special_exponent : forall z,
 N.isnan z = false -> N.isinf z = false -> N.fexp z < 255.
Proof.
 intros z Hn Hi. unfold N.isnan,N.isinf in *.
 pose proof (Z.mod_pos_bound (z / 8388608) 256 ltac:(lia)) as He.
 unfold N.fexp in *. destruct ((z/8388608) mod 256 =?255) eqn:E.
 - destruct (N.fman z =?0);discriminate.
 - apply Z.eqb_neq in E;lia.
Qed.

(* This is an internal finite-case lemma. No global input restriction is added. *)
Theorem finite_fma_bridge : forall a x y,
 0 <= a < 4294967296 -> 0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
 N.isnan a=false -> N.isnan x=false -> N.isnan y=false ->
 N.isinf a=false -> N.isinf x=false -> N.isinf y=false ->
 lane_related (N.nl_fma a x y) (R.rv_ffma x y a).
Proof.
 intros a x y Ha Hx Hy Na Nx Ny Ia Ix Iy. left.
 assert (Sa:N.issnan a=false) by (unfold N.issnan;rewrite Na;reflexivity).
 assert (Sx:N.issnan x=false) by (unfold N.issnan;rewrite Nx;reflexivity).
 assert (Sy:N.issnan y=false) by (unfold N.issnan;rewrite Ny;reflexivity).
 assert (Ea:N.fexp a<255) by (apply no_special_exponent;assumption).
 assert (Ex:N.fexp x<255) by (apply no_special_exponent;assumption).
 assert (Ey:N.fexp y<255) by (apply no_special_exponent;assumption).
 pose proof (finite_recipe_value a Ha Ea) as Va.
 pose proof (finite_recipe_value x Hx Ex) as Vx.
 pose proof (finite_recipe_value y Hy Ey) as Vy.
 unfold N.nl_fma. rewrite Sa,Sx,Sy,Na,Nx,Ny,Ix,Iy,Ia.
 cbn [andb orb]. rewrite ?andb_false_r. cbn [andb orb].
 destruct (N.fin_me x) as [mx ex] eqn:Mx.
 destruct (N.fin_me y) as [my ey] eqn:My.
 destruct (N.fin_me a) as [ma ea] eqn:Ma.
 cbn [fst snd] in Vx,Vy,Va.
 unfold R.rv_ffma.
 change (fp32_eq
  (R.of32 (R.bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE
    (mx*my*2^(ex+ey-Z.min (ex+ey) ea)+ma*2^(ea-Z.min (ex+ey) ea))
    (Z.min (ex+ey) ea)
    (if andb (orb (N.iszero x) (N.iszero y)) (N.iszero a)
     then andb (xorb (N.fsgn x) (N.fsgn y)) (N.fsgn a) else false))))
  (R.of32 (R.bits32 (Binary.Bfma 24 128 eq_refl eq_refl R.rv_nan3 BinarySingleNaN.mode_NE
    (R.of32 x) (R.of32 y) (R.of32 a))))).
 rewrite !RN.of32_bits32.
 apply normalized_fma_value;try (apply finite_decoded;assumption).
 rewrite align_dyadics,product_dyadics. rewrite Vx,Vy,Va. reflexivity.
Qed.
Print Assumptions finite_fma_bridge.
