From Coq Require Import ZArith Bool Lia Eqdep_dec.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel RvvNan.
Local Open Scope Z_scope.
Lemma nl_nan_to_rv : forall z, 0 <= z -> NeonLib.isnan z = true -> RvvModel.isnan32 z = true.
Proof.
 intros z Hz H. apply RvvNan.isnan32_fields; [assumption|].
 apply NeonLibFacts.isnan_fields in H. destruct H as [He Hm].
 split; [assumption|]. pose proof (Z.mod_pos_bound z 8388608 ltac:(lia)); lia.
Qed.
Lemma fp_mul_nan_left : forall x y, Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof.
 intros x y H; destruct x; cbn in H; try discriminate.
 destruct y; reflexivity.
Qed.
Lemma fp_mul_nan_right : forall x y, Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof.
 intros x y H; destruct y; cbn in H; try discriminate.
 destruct x; reflexivity.
Qed.
Lemma nl_quiet_nan : forall f, NeonLib.isnan (NeonLib.bits32 f) = true ->
 RvvModel.isnan32 (quiet (NeonLib.bits32 f)) = true.
Proof.
 intros f H. apply nl_nan_to_rv.
 - pose proof (NeonLib.bits32_range f). unfold M32 in H0.
   unfold quiet; destruct (fman (NeonLib.bits32 f) <? 4194304); lia.
 - apply isnan_quiet; [apply NeonLib.bits32_range|assumption].
Qed.
Lemma nl_mul_qcp_related : forall x y,
 nan_eqv (nl_fmul (NeonLib.bits32 x) (NeonLib.bits32 y)) (RvvModel.bits32 (fp32_mul x y)).
Proof.
 intros x y. unfold nl_fmul, nl_fbin, nl_procnan.
 rewrite !NeonLib.of32_bits32.
 destruct (issnan (NeonLib.bits32 x)) eqn:HsX.
 - assert (HX : NeonLib.isnan (NeonLib.bits32 x) = true).
   { unfold issnan in HsX; apply andb_true_iff in HsX; tauto. }
   right; split; [apply nl_quiet_nan; assumption|].
   apply nan_bits_isnan32, fp_mul_nan_left. apply NeonLibFacts.isnan_is_nan_iff; assumption.
 - destruct (issnan (NeonLib.bits32 y)) eqn:HsY.
   + assert (HY : NeonLib.isnan (NeonLib.bits32 y) = true).
     { unfold issnan in HsY; apply andb_true_iff in HsY; tauto. }
     right; split; [apply nl_quiet_nan; assumption|].
     apply nan_bits_isnan32, fp_mul_nan_right. apply NeonLibFacts.isnan_is_nan_iff; assumption.
   + destruct (NeonLib.isnan (NeonLib.bits32 x)) eqn:HX.
     * right; split.
       -- apply nl_nan_to_rv; [pose proof (NeonLib.bits32_range x); lia|assumption].
       -- apply nan_bits_isnan32, fp_mul_nan_left. apply NeonLibFacts.isnan_is_nan_iff; assumption.
     * destruct (NeonLib.isnan (NeonLib.bits32 y)) eqn:HY.
       -- right; split.
          ++ apply nl_nan_to_rv; [pose proof (NeonLib.bits32_range y); lia|assumption].
          ++ apply nan_bits_isnan32, fp_mul_nan_right. apply NeonLibFacts.isnan_is_nan_iff; assumption.
       -- destruct (NeonLib.isnan (NeonLib.bits32 (fp32_mul x y))) eqn:HP.
          ++ right; split; [reflexivity|]. apply nl_nan_to_rv; [pose proof (RvvModel.bits32_range (fp32_mul x y)); lia|assumption].
          ++ left; reflexivity.
Qed.
Lemma SF2B_congr : forall (x y : SpecFloat.spec_float)
 (Hx : @SpecFloat.valid_binary 24 128 x = true) (Hy : @SpecFloat.valid_binary 24 128 y = true),
 x = y -> @BinarySingleNaN.SF2B 24 128 x Hx = @BinarySingleNaN.SF2B 24 128 y Hy.
Proof. intros x y Hx Hy E; subst y. f_equal. apply UIP_dec. apply Bool.bool_dec. Qed.
Lemma fp32_mul_comm : forall x y, fp32_mul x y = fp32_mul y x.
Proof.
 intros x y. unfold fp32_mul, Binary.Bmult.
 destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl.
 all: try reflexivity.
 all: try (rewrite (Bool.xorb_comm sx sy); reflexivity).
 f_equal. apply SF2B_congr.
 rewrite (Bool.xorb_comm sx sy), (Pos.mul_comm mx my), (Z.add_comm ex ey). reflexivity.
Qed.
Lemma nl_rv_mul_related : forall x y,
 nan_eqv (nl_fmul (NeonLib.bits32 x) (NeonLib.bits32 y)) (rv_fmul (RvvModel.bits32 x) (RvvModel.bits32 y)).
Proof. intros. eapply nan_eqv_trans; [apply nl_mul_qcp_related|apply fp32_mul_nan_eqv]. Qed.
Lemma nl_rv_mul_swap_related : forall x y,
 nan_eqv (nl_fmul (NeonLib.bits32 y) (NeonLib.bits32 x)) (rv_fmul (RvvModel.bits32 x) (RvvModel.bits32 y)).
Proof.
 intros. eapply nan_eqv_trans; [apply nl_mul_qcp_related|].
 rewrite fp32_mul_comm. apply fp32_mul_nan_eqv.
Qed.
Print Assumptions nl_rv_mul_related.
Print Assumptions nl_rv_mul_swap_related.
Lemma nl_mul_nonnegative : forall x y, 0 <= nl_fmul (NeonLib.bits32 x) (NeonLib.bits32 y).
Proof.
 intros x y. unfold nl_fmul, nl_fbin, nl_procnan.
 pose proof (NeonLib.bits32_range x) as HX; pose proof (NeonLib.bits32_range y) as HY.
 destruct (issnan (NeonLib.bits32 x)); [unfold quiet; destruct (fman (NeonLib.bits32 x) <? 4194304); lia|].
 destruct (issnan (NeonLib.bits32 y)); [unfold quiet; destruct (fman (NeonLib.bits32 y) <? 4194304); lia|].
 destruct (NeonLib.isnan (NeonLib.bits32 x)); [lia|].
 destruct (NeonLib.isnan (NeonLib.bits32 y)); [lia|].
 destruct (NeonLib.isnan (NeonLib.bits32 (fp32_mul (NeonLib.of32 (NeonLib.bits32 x)) (NeonLib.of32 (NeonLib.bits32 y)))));
 [unfold DEFNAN; lia|pose proof (NeonLib.bits32_range (fp32_mul (NeonLib.of32 (NeonLib.bits32 x)) (NeonLib.of32 (NeonLib.bits32 y)))); lia].
Qed.
