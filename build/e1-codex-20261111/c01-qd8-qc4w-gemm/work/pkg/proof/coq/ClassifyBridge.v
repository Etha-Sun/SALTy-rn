From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib FloatOrder FloatBridge.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Module F := FloatOrder.
Local Open Scope Z_scope.

Definition float_isinf (f:fp32) := match f with Binary.B754_infinity _ _ _ => true | _ => false end.
Definition float_iszero (f:fp32) := match f with Binary.B754_zero _ _ _ => true | _ => false end.
Definition class_agrees z f := N.isnan z=Binary.is_nan 24 128 f /\
 N.isinf z=float_isinf f /\ N.iszero z=float_iszero f /\
 (N.isnan z=false ->N.fsgn z=Binary.Bsign 24 128 f).

Lemma decode_classification : forall z,0<=z<4294967296 ->class_agrees z (R.of32 z).
Proof.
 intros z Hz. destruct (F.decomp z Hz) as [s [ex [mx [Hs [Hex [Hmx E]]]]]]. subst z.
 assert (Ee:N.fexp (s*2147483648+ex*8388608+mx)=ex) by (apply F.f_ex;assumption).
 assert (Em:N.fman (s*2147483648+ex*8388608+mx)=mx) by (apply F.f_mx;assumption).
 assert (Es:N.fsgn (s*2147483648+ex*8388608+mx)=(s=?1)) by (apply F.f_sg;assumption).
 assert (Ez:N.iszero (s*2147483648+ex*8388608+mx)=((ex=?0)&&(mx=?0))%bool).
 { unfold N.iszero. rewrite F.f_u31 by assumption.
   destruct (Z.eqb_spec ex 0), (Z.eqb_spec mx 0);try subst ex;try subst mx;
   cbn [andb];apply Z.eqb_eq || apply Z.eqb_neq;lia. }
 unfold class_agrees.
 destruct (Z.eq_dec ex 0) as [E0|E0].
 { subst ex. destruct (Z.eq_dec mx 0) as [M0|M0].
   - pose proof (F.of32_zero s 0 mx Hs Hex Hmx eq_refl M0) as Ef.
     rewrite Ef. unfold N.isnan,N.isinf. rewrite Ee,Em,Es,Ez. subst mx. repeat split;reflexivity.
   - destruct (F.of32_sub s 0 mx Hs Hex Hmx eq_refl ltac:(lia)) as [p Ef]. 
     rewrite Ef. unfold N.isnan,N.isinf. rewrite Ee,Em,Es,Ez.
     assert (M:(mx=?0)=false) by (apply Z.eqb_neq;exact M0). rewrite M. repeat split;reflexivity. }
 destruct (Z.eq_dec ex 255) as [E255|E255].
 { subst ex. destruct (Z.eq_dec mx 0) as [M0|M0].
   - pose proof (F.of32_inf s 255 mx Hs Hex Hmx eq_refl M0) as Ef.
     rewrite Ef. unfold N.isnan,N.isinf. rewrite Ee,Em,Es,Ez. subst mx. repeat split;reflexivity.
   - assert (Hnan:Binary.is_nan 24 128 (R.of32 (s*2147483648+255*8388608+mx))=true).
     { apply RN.isnan32_is_nan;[lia|]. rewrite <-nan_tests_same by lia.
       unfold N.isnan. rewrite Ee,Em. apply andb_true_iff;split;[reflexivity|].
       apply negb_true_iff,Z.eqb_neq;exact M0. }
     destruct (R.of32 (s*2147483648+255*8388608+mx)) as [b|b|b pl Hp|b mm ee Hb];try discriminate Hnan.
     unfold N.isnan,N.isinf. rewrite Ee,Em,Ez.
     assert (M:(mx=?0)=false) by (apply Z.eqb_neq;exact M0). rewrite M. repeat split;try reflexivity;discriminate. }
 destruct (F.of32_norm s ex mx Hs Hex Hmx ltac:(lia)) as [p Ef]. 
 rewrite Ef. unfold N.isnan,N.isinf. rewrite Ee,Em,Es,Ez.
 assert (E1:(ex=?255)=false) by (apply Z.eqb_neq;exact E255).
 assert (E2:(ex=?0)=false) by (apply Z.eqb_neq;exact E0).
 rewrite E1,E2. repeat split;reflexivity.
Qed.
Print Assumptions decode_classification.
