From Coq Require Import ZArith Bool Lia.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
Require Import VektoRvv.RvvModel NeonLib.NeonLib.
From C25 Require Import FloatOrder.
Module R := VektoRvv.RvvModel.
Module N := NeonLib.NeonLib.
Module F := FloatOrder.
Local Open Scope Z_scope.
Definition raw_shape (s ex mx:Z) : SpecFloat.spec_float :=
 if ex=?255 then SpecFloat.S754_infinity (s=?1)
 else if ex=?0 then
   if mx=?0 then SpecFloat.S754_zero (s=?1)
   else SpecFloat.S754_finite (s=?1) (Z.to_pos mx) (-149)
 else SpecFloat.S754_finite (s=?1) (Z.to_pos (mx+8388608)) (ex-150).
Lemma raw_decode : forall s ex mx,
 0<=s<=1 ->0<=ex<256 ->0<=mx<8388608 ->
 N.isnan (s*2147483648+ex*8388608+mx)=false ->
 @BinarySingleNaN.B2SF 24 128 (@Binary.B2BSN 24 128 (R.of32 (s*2147483648+ex*8388608+mx))) = raw_shape s ex mx.
Proof.
 intros s ex mx Hs He Hm Hn.
 unfold N.isnan,N.fexp,N.fman in Hn. rewrite F.f_ex,F.f_mx in Hn by assumption.
 unfold raw_shape.
 destruct (Z.eqb_spec ex 255) as [Ei|Ei].
 - assert (M:mx=0).
   { cbn [andb] in Hn. apply negb_false_iff,Z.eqb_eq in Hn;exact Hn. }
   rewrite (F.of32_inf s ex mx Hs He Hm Ei M);reflexivity.
 - destruct (Z.eqb_spec ex 0) as [E0|E0].
   + destruct (Z.eqb_spec mx 0) as [M0|M0].
     * rewrite (F.of32_zero s ex mx Hs He Hm E0 M0);reflexivity.
     * destruct (F.of32_sub s ex mx Hs He Hm E0 ltac:(lia)) as [p Ep]. rewrite Ep;reflexivity.
   + destruct (F.of32_norm s ex mx Hs He Hm ltac:(lia)) as [p Ep]. rewrite Ep.
     cbn [Binary.B2BSN BinarySingleNaN.B2SF]. replace (ex + -149 -1) with (ex-150) by lia;reflexivity.
Qed.
Print Assumptions raw_decode.
Definition raw_key (s ex mx:Z) := if s=?1 then -(ex*8388608+mx) else ex*8388608+mx.
Ltac compare_arith :=
 repeat match goal with
 | |- context [Z.compare ?a ?b] => destruct (Z.compare_spec a b);try lia
 end;reflexivity.
Lemma raw_compare : forall s t ex ey mx my,
 0<=s<=1 ->0<=t<=1 ->0<=ex<256 ->0<=ey<256 ->
 0<=mx<8388608 ->0<=my<8388608 ->
 (ex=255 ->mx=0) ->(ey=255 ->my=0) ->
 SpecFloat.SFcompare (raw_shape s ex mx) (raw_shape t ey my) =
 Some (Z.compare (raw_key s ex mx) (raw_key t ey my)).
Proof.
 intros s t ex ey mx my Hs Ht He Hf Hm Hn Hix Hiy.
 unfold raw_shape,raw_key.
 destruct (Z.eqb_spec ex 255);destruct (Z.eqb_spec ey 255);
 try (specialize (Hix ltac:(assumption));subst mx);
 try (specialize (Hiy ltac:(assumption));subst my).
 all: try (destruct (Z.eqb_spec ex 0));try (destruct (Z.eqb_spec ey 0));
 try (destruct (Z.eqb_spec mx 0));try (destruct (Z.eqb_spec my 0)).
 all: destruct (Z.eqb_spec s 1);destruct (Z.eqb_spec t 1);
 cbn [SpecFloat.SFcompare];try compare_arith.
 all: fold Pos.compare;rewrite ?Pos2Z.inj_compare;
 rewrite ?Z2Pos.id by lia;compare_arith.
Qed.
Print Assumptions raw_compare.
Lemma key_shape : forall s ex mx,
 0<=s<=1 ->0<=ex<256 ->0<=mx<8388608 ->
 N.fkey (s*2147483648+ex*8388608+mx)=raw_key s ex mx.
Proof.
 intros s ex mx Hs He Hm.
 assert (Es:N.fsgn(s*2147483648+ex*8388608+mx)=(s=?1)) by (apply F.f_sg;assumption).
 unfold N.fkey. rewrite Es,F.f_u31 by assumption. unfold raw_key.
 destruct (Z.eqb_spec s 1);[reflexivity|]. assert (s=0) by lia;subst s;ring.
Qed.
Lemma no_nan_inf_shape : forall s ex mx,
 0<=s<=1 ->0<=ex<256 ->0<=mx<8388608 ->
 N.isnan(s*2147483648+ex*8388608+mx)=false ->ex=255 ->mx=0.
Proof.
 intros s ex mx Hs He Hm Hn Ei.
 unfold N.isnan,N.fexp,N.fman in Hn. rewrite F.f_ex,F.f_mx in Hn by assumption.
 rewrite Ei,Z.eqb_refl in Hn. cbn [andb] in Hn.
 apply negb_false_iff,Z.eqb_eq in Hn;assumption.
Qed.
Theorem bcompare_key : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->N.isnan a=false ->N.isnan b=false ->
 Binary.Bcompare 24 128 (R.of32 a) (R.of32 b)=Some(Z.compare(N.fkey a)(N.fkey b)).
Proof.
 intros a b Ha Hb Na Nb.
 destruct (F.decomp a Ha) as [s [ex [mx [Hs [He [Hm Ea]]]]]].
 destruct (F.decomp b Hb) as [t [ey [my [Ht [Hf [Hn Eb]]]]]]. subst a b.
 unfold Binary.Bcompare,BinarySingleNaN.Bcompare.
 rewrite !raw_decode by assumption. rewrite !key_shape by assumption.
 apply raw_compare;try assumption.
 - exact (no_nan_inf_shape s ex mx Hs He Hm Na).
 - exact (no_nan_inf_shape t ey my Ht Hf Hn Nb).
Qed.
Print Assumptions bcompare_key.
Lemma key_nonzero_injective : forall a b,
 0<=a<4294967296 ->0<=b<4294967296 ->
 N.fkey a=N.fkey b ->N.fkey a<>0 ->a=b.
Proof.
 intros a b Ha Hb E Hnz.
 destruct (F.decomp a Ha) as [s [ex [mx [Hs [He [Hm Ea]]]]]].
 destruct (F.decomp b Hb) as [t [ey [my [Ht [Hf [Hn Eb]]]]]]. subst a b.
 rewrite (key_shape s ex mx Hs He Hm),(key_shape t ey my Ht Hf Hn) in E.
 rewrite (key_shape s ex mx Hs He Hm) in Hnz. unfold raw_key in E,Hnz.
 destruct (Z.eqb_spec s 1);destruct (Z.eqb_spec t 1);lia.
Qed.
Lemma key_zero_bits : forall a,0<=a<4294967296 ->N.fkey a=0 ->a=0 \/ a=2147483648.
Proof.
 intros a Ha E.
 destruct (F.decomp a Ha) as [s [ex [mx [Hs [He [Hm Ea]]]]]]. subst a.
 rewrite (key_shape s ex mx Hs He Hm) in E. unfold raw_key in E.
 destruct (Z.eqb_spec s 1);lia.
Qed.
Print Assumptions key_nonzero_injective.
Print Assumptions key_zero_bits.
