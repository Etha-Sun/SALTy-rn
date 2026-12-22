From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Binary.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
Local Open Scope Z_scope.

Lemma bsqrt_nan_eqv : forall x : fp32,
 nan_eqv (bits32 (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE x))
         (rv_fsqrt (bits32 x)).
Proof.
 intros x. unfold rv_fsqrt. rewrite of32_bits32. unfold Binary.Bsqrt. apply BSN2B_nan_eqv.
Qed.

Lemma sqrt_nan_input : forall x : fp32, Binary.is_nan 24 128 x = true ->
 Binary.is_nan 24 128 (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE x) = true.
Proof.
 intros x H. unfold Binary.Bsqrt. rewrite Binary.is_nan_BSN2B.
 destruct x; simpl in H; try discriminate; reflexivity.
Qed.


Lemma sqrt_neg_nonzero_nan : forall x, 0 <= x < 4294967296 ->
 (fsgn x && negb (iszero x))%bool = true ->
 Binary.is_nan 24 128 (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE (of32 x)) = true.
Proof.
 intros x Hx H. apply andb_true_iff in H as [Hs Hz].
 assert (Hb : bits32 (of32 x) = x) by (apply bits32_of32; unfold M32; lia).
 pose proof (Bits.split_bits_of_binary_float_correct 23 8 eq_refl eq_refl (of32 x)) as Hsp.
 change (Bits.bits_of_binary_float 23 8 (of32 x)) with (bits32 (of32 x)) in Hsp.
 rewrite Hb in Hsp. unfold Bits.split_bits in Hsp.
 unfold fsgn in Hs. unfold iszero in Hz.
 unfold Binary.Bsqrt. rewrite Binary.is_nan_BSN2B.
 Timeout 20 destruct (of32 x) as [s|s|s pl Hp|s m e Hm].
 - cbn in Hsp. injection Hsp as H1 H2 H3.
   exfalso. apply Bool.negb_true_iff in Hz. apply Z.eqb_neq in Hz. apply Hz. clear Hz.
   pose proof (Z.div_mod x 8388608 ltac:(lia)) as D1. pose proof (Z.div_mod (x/8388608) 256 ltac:(lia)) as D2.
   
   assert (E : x = 2147483648 * ((x/8388608)/256)) by (lia).
   
   apply Z.mod_divide; [lia|]. exists (x/8388608/256). lia.
 - cbn in Hsp. injection Hsp as H1 H2 H3.
   rewrite Hs in H1. subst s. reflexivity.
 - reflexivity.
 - unfold Bits.split_bits_of_binary_float in Hsp.
   assert (H1 : (2147483648 <=? x) = s).
   { apply (f_equal (fun t => fst (fst t))) in Hsp. cbv beta in Hsp. cbn [fst] in Hsp.
     destruct (0 <=? Z.pos m - 2^23); cbn [fst] in Hsp; exact Hsp. }
   rewrite Hs in H1. subst s. reflexivity.
Qed.

Lemma isnan_equiv : forall z, 0 <= z < 4294967296 -> isnan32 z = isnan z.
Proof. intros. unfold isnan32. apply isnan_arith; assumption. Qed.

Lemma nan_eqv_nan_r : forall a b, nan_eqv a b -> isnan32 a = true -> isnan32 b = true.
Proof. intros a b [->|[_ H]] Ha; [exact Ha|exact H]. Qed.

Lemma nl_fsqrt_range : forall x, 0 <= x < 4294967296 -> 0 <= nl_fsqrt x < 4294967296.
Proof.
 intros x Hx. unfold nl_fsqrt.
 destruct (isnan x); [apply quiet_range; assumption|].
 destruct (fsgn x && negb (iszero x)); [unfold DEFNAN; lia|apply bits32_range].
Qed.

(* The AArch64 FSQRT model and the RVV vfsqrt model agree up to NaN identity, for every 32-bit pattern. *)
Lemma nl_fsqrt_rv : forall x, 0 <= x < 4294967296 ->
 nan_eqv (nl_fsqrt x) (rv_fsqrt x).
Proof.
 intros x Hx. pose proof (bsqrt_nan_eqv (of32 x)) as B. rewrite (bits32_of32 x) in B by (unfold M32; lia).
 unfold nl_fsqrt.
 destruct (isnan x) eqn:Ex.
 - right. split.
   + rewrite isnan_equiv by (apply quiet_range; assumption). apply isnan_quiet; assumption.
   + eapply nan_eqv_nan_r; [exact B|]. apply nan_bits_isnan32. apply sqrt_nan_input. apply nan_of32; [lia|assumption].
 - destruct (fsgn x && negb (iszero x))%bool eqn:Es.
   + right. split; [reflexivity|].
     eapply nan_eqv_nan_r; [exact B|]. apply nan_bits_isnan32. apply sqrt_neg_nonzero_nan; assumption.
   + exact B.
Qed.
