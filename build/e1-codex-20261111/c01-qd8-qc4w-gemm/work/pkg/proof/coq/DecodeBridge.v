From Coq Require Import ZArith Bool Lia Reals Lra.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.Bits.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib FloatOrder.
Module R := VektoRvv.RvvModel.
Module N := NeonLib.NeonLib.
Module F := FloatOrder.
Local Open Scope Z_scope.
Definition float_me (f:fp32) : Z*Z := match f with
 | Binary.B754_zero _ _ _ => (0,-149)
 | Binary.B754_finite _ _ s m e _ => ((if s then -(Z.pos m) else Z.pos m),e)
 | _ => (0,0)
 end.
Lemma finite_recipe_decode : forall z, 0 <= z < 4294967296 -> N.fexp z < 255 ->
 N.fin_me z = float_me (R.of32 z).
Proof.
 intros z Hz He.
 destruct (F.decomp z Hz) as [s [ex [mx [Hs [Hex [Hmx E]]]]]]. subst z.
 assert (Eex:N.fexp (s*2147483648+ex*8388608+mx)=ex) by (apply F.f_ex;assumption).
 assert (Emx:N.fman (s*2147483648+ex*8388608+mx)=mx) by (apply F.f_mx;assumption).
 assert (Esg:N.fsgn (s*2147483648+ex*8388608+mx)=(s=?1)) by (apply F.f_sg;assumption).
 rewrite Eex in He.
 unfold N.fin_me. rewrite Eex,Emx,Esg.
 destruct (Z.eq_dec ex 0) as [E0|E0].
 - subst ex. cbn [Z.eqb].
   destruct (Z.eq_dec mx 0) as [E1|E1].
   + rewrite (F.of32_zero s 0 mx Hs Hex Hmx eq_refl E1). subst mx.
     destruct (s=?1);reflexivity.
   + destruct (F.of32_sub s 0 mx Hs Hex Hmx eq_refl ltac:(lia)) as [Hf Ef].
     rewrite Ef. cbn [float_me]. rewrite Z2Pos.id by lia. reflexivity.
 - assert (Ecmp:(ex=?0)=false) by (apply Z.eqb_neq;exact E0).
   rewrite Ecmp. destruct (F.of32_norm s ex mx Hs Hex Hmx ltac:(lia)) as [Hf Ef].
   rewrite Ef. cbn [float_me]. rewrite Z2Pos.id by lia.
   replace (ex + -149 - 1) with (ex-150) by lia. reflexivity.
Qed.
Lemma finite_decoded : forall z, 0 <= z < 4294967296 -> N.fexp z < 255 ->
 Binary.is_finite 24 128 (R.of32 z)=true.
Proof.
 intros z Hz He.
 destruct (F.decomp z Hz) as [s [ex [mx [Hs [Hex [Hmx E]]]]]]. subst z.
   assert (Ee:N.fexp(s*2147483648+ex*8388608+mx)=ex) by (apply F.f_ex;assumption).
   rewrite Ee in He. destruct (Z.eq_dec ex 0) as [E0|E0].
   - subst ex. destruct (Z.eq_dec mx 0) as [E1|E1].
     + rewrite (F.of32_zero s 0 mx Hs Hex Hmx eq_refl E1);reflexivity.
     + destruct (F.of32_sub s 0 mx Hs Hex Hmx eq_refl ltac:(lia)) as [p E]. rewrite E;reflexivity.
   - destruct (F.of32_norm s ex mx Hs Hex Hmx ltac:(lia)) as [p E]. rewrite E;reflexivity.
Qed.
Lemma finite_recipe_value : forall z, 0 <= z < 4294967296 -> N.fexp z < 255 ->
 F2R (Float radix2 (fst (N.fin_me z)) (snd (N.fin_me z))) = Binary.B2R 24 128 (R.of32 z).
Proof.
 intros z Hz He. rewrite finite_recipe_decode by assumption.
 pose proof (finite_decoded z Hz He) as Hf.
 destruct (R.of32 z) as [s|s|s pl Hp|s m e Hb];try discriminate Hf.
 - cbn [float_me fst snd Binary.B2R]. unfold F2R. simpl. ring.
 - cbn [float_me fst snd Binary.B2R]. destruct s;reflexivity.
Qed.
Print Assumptions finite_recipe_decode.
Print Assumptions finite_recipe_value.
