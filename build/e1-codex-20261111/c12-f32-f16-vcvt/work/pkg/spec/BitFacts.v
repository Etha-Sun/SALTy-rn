From Coq Require Import ZArith Lia Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma c12_of32_B2FF : forall b,
 Binary.B2FF 24 128 (of32 b)=Bits.binary_float_of_bits_aux 23 8 b.
Proof.
 intros. unfold of32,fp32_of_bits,Bits.b32_of_bits,Bits.binary_float_of_bits.
 apply Binary.B2FF_FF2B.
Qed.
Lemma c12_bias_decode : forall b,
 1073741824<=b<2147483648 -> b mod 8388608=0 ->
 Binary.B2FF 24 128 (of32 b)=
 if Z.eqb (b/8388608) 255 then F754_infinity false
 else F754_finite false 8388608 (b/8388608-150).
Proof.
 intros b Hb Hm. rewrite c12_of32_B2FF.
 assert (He:128<=b/8388608<256).
 { split;[apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound];lia. }
 assert (Es:Zle_bool 2147483648 b=false) by (apply Zle_bool_false;lia).
 assert (Ee:(b/8388608) mod 256=b/8388608) by (apply Z.mod_small;lia).
 assert (E0:(b/8388608 =? 0)=false) by (apply Z.eqb_neq;lia).
 unfold Bits.binary_float_of_bits_aux,Bits.split_bits.
 change (Zpower 2 23) with 8388608. change (Zpower 2 8) with 256.
 change (8388608*256) with 2147483648.
 rewrite Es,Hm,Ee. cbv zeta iota beta.
 assert (E0':Zeq_bool (b/8388608) 0=false) by (apply Zeq_bool_false;lia).
 rewrite E0'. change (SpecFloat.emin (23+1) (2^(8-1))) with (-149).
 change (0+8388608) with 8388608. cbv iota beta zeta.
 destruct (b/8388608 =? 255) eqn:E255.
 - apply Z.eqb_eq in E255. rewrite E255. reflexivity.
 - apply Z.eqb_neq in E255. rewrite Zeq_bool_false by exact E255.
   f_equal;lia.
Qed.
Print Assumptions c12_of32_B2FF.
Print Assumptions c12_bias_decode.
From C12 Require Import Numeric.
Lemma c12_bias_bits_bounds : forall z,
 let b:=Z.max (Z.land z 2139095040) 1073741824 in
 1073741824<=b<2147483648 /\ b mod 8388608=0.
Proof.
 intro z;cbv zeta.
 assert (B:0<=Z.land z 2139095040<2147483648).
 { assert (E:Z.land z 2139095040 mod 2^31=Z.land z 2139095040).
   { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc. reflexivity. }
   change 2147483648 with (2^31). rewrite <- E. apply Z.mod_pos_bound;lia. }
 destruct (Z.max_spec (Z.land z 2139095040) 1073741824) as [[H E]|[H E]];rewrite E;split;try lia.
 - reflexivity.
 - apply c12_exp_mask_fraction.
Qed.
Lemma c12_of32_sign_positive : forall b,0<=b<2147483648 ->
 Binary.Bsign 24 128 (of32 b)=false.
Proof.
 intros b Hb. unfold of32,fp32_of_bits,Bits.b32_of_bits,Bits.binary_float_of_bits.
 rewrite Binary.Bsign_FF2B.
 unfold Bits.binary_float_of_bits_aux,Bits.split_bits.
 change (Zpower 2 23) with 8388608. change (Zpower 2 8) with 256.
 change (8388608*256) with 2147483648.
 assert (Es:Zle_bool 2147483648 b=false) by (apply Zle_bool_false;lia).
 rewrite Es. cbv zeta iota beta.
 repeat first [ progress cbn [Binary.sign_FF] |
  match goal with |- context [if ?c then _ else _] => destruct c end |
  match goal with |- context [match ?m with Z0 => _ | Zpos _ => _ | Zneg _ => _ end] => destruct m end ];reflexivity.
Qed.
Lemma c12_bias_real_positive : forall b,
 1073741824<=b<2147483648 -> b mod 8388608=0 ->
 Binary.is_finite 24 128 (of32 b)=true ->
 (2<=Binary.B2R 24 128 (of32 b))%R.
Proof.
 intros b Hb Hm HF. pose proof (c12_bias_decode b Hb Hm) as E.
 assert (Eb:(b/8388608 =? 255)=false).
 { destruct (b/8388608 =? 255);[|reflexivity].
   destruct (of32 b);try discriminate HF;discriminate E. }
 rewrite <- Binary.FF2R_B2FF,E,Eb.
 change (2 <= IZR 8388608*bpow radix2 (b/8388608-150))%R.
 change (IZR 8388608) with (bpow radix2 23). rewrite <- bpow_plus.
 change 2%R with (bpow radix2 1).
 assert (He:128<=b/8388608) by (apply Z.div_le_lower_bound;lia).
 apply bpow_le;lia.
Qed.
Print Assumptions c12_bias_bits_bounds.
Print Assumptions c12_of32_sign_positive.
Print Assumptions c12_bias_real_positive.
