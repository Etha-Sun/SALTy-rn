From Coq Require Import ZArith Bool Lia Eqdep_dec.
From SimpleC.SL Require Import FloatLib.
From Flocq.IEEE754 Require Import Binary.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan NeonLib.NeonLib.
Module R := VektoRvv.RvvModel.
Module RN := VektoRvv.RvvNan.
Module N := NeonLib.NeonLib.
Local Open Scope Z_scope.

Lemma nan_tests_same : forall z, 0 <= z -> N.isnan z = R.isnan32 z.
Proof.
 intros z Hz.
 assert (H : N.isnan z = true <-> R.isnan32 z = true).
 { rewrite RN.isnan32_fields by exact Hz.
   unfold N.isnan,N.fexp,N.fman.
   rewrite andb_true_iff, negb_true_iff, Z.eqb_eq, Z.eqb_neq.
   pose proof (Z.mod_pos_bound z 8388608 ltac:(lia));lia. }
 destruct (N.isnan z); destruct (R.isnan32 z); intuition congruence.
Qed.
Lemma quiet_is_nan : forall z, 0 <= z -> N.isnan z = true -> R.isnan32 (N.quiet z) = true.
Proof.
 intros z Hz Hnan. unfold N.quiet.
 destruct (N.fman z <? 4194304) eqn:Hs.
 - apply Z.ltb_lt in Hs. unfold N.fman in Hs.
   assert (Hfields : (z / 8388608) mod 256 = 255 /\ 0 < z mod 8388608).
   { apply RN.isnan32_fields; [exact Hz|]. rewrite <- nan_tests_same by exact Hz;exact Hnan. }
   pose proof (Z.div_mod z 8388608 ltac:(lia)) as E.
   assert (Hd : (z+4194304)/8388608 = z/8388608).
   { replace (z+4194304) with ((z mod 8388608+4194304)+(z/8388608)*8388608) by nia.
     rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
   assert (Hm : (z+4194304) mod 8388608 = z mod 8388608+4194304).
   { replace (z+4194304) with ((z mod 8388608+4194304)+(z/8388608)*8388608) by nia.
     rewrite Z.mod_add by lia. apply Z.mod_small;lia. }
   apply RN.isnan32_fields; [lia|]. rewrite Hd,Hm;lia.
 - rewrite <- nan_tests_same by exact Hz;exact Hnan.
Qed.
Lemma issnan_implies_nan : forall z, N.issnan z = true -> N.isnan z = true.
Proof. intros z H. unfold N.issnan in H. apply andb_true_iff in H;tauto. Qed.

Lemma procnan_some : forall x y r, 0 <= x -> 0 <= y ->
 N.nl_procnan x y = Some r ->
 R.isnan32 r = true /\ (N.isnan x = true \/ N.isnan y = true).
Proof.
 intros x y r Hx Hy H. unfold N.nl_procnan in H.
 destruct (N.issnan x) eqn:Sx.
 { inversion H;subst. apply issnan_implies_nan in Sx. split; [apply quiet_is_nan;assumption|tauto]. }
 destruct (N.issnan y) eqn:Sy.
 { inversion H;subst. apply issnan_implies_nan in Sy. split; [apply quiet_is_nan;assumption|tauto]. }
 destruct (N.isnan x) eqn:Nx.
 { inversion H;subst. split; [rewrite <- nan_tests_same by assumption;exact Nx|tauto]. }
 destruct (N.isnan y) eqn:Ny.
 { inversion H;subst. split; [rewrite <- nan_tests_same by assumption;exact Ny|tauto]. }
 discriminate.
Qed.

Lemma qcp_mul_nan_operand : forall x y,
 Binary.is_nan 24 128 x = true \/ Binary.is_nan 24 128 y = true ->
 Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof.
 intros x y [H|H].
 - destruct x;try discriminate H;destruct y;reflexivity.
 - destruct y;try discriminate H;destruct x;reflexivity.
Qed.

Lemma neon_mul_qcp : forall x y, 0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
 RN.nan_eqv (N.nl_fmul x y) (R.bits32 (fp32_mul (R.of32 x) (R.of32 y))).
Proof.
 intros x y Hx Hy. unfold N.nl_fmul,N.nl_fbin.
 destruct (N.nl_procnan x y) as [r|] eqn:E.
 - pose proof (procnan_some x y r ltac:(lia) ltac:(lia) E) as [Hr Hin].
   right;split;[exact Hr|]. apply RN.nan_bits_isnan32.
   apply qcp_mul_nan_operand. destruct Hin as [H|H].
   + left. apply RN.isnan32_is_nan;[lia|]. rewrite <- nan_tests_same by lia;exact H.
   + right. apply RN.isnan32_is_nan;[lia|]. rewrite <- nan_tests_same by lia;exact H.
 - destruct (N.isnan (N.bits32 (fp32_mul (N.of32 x) (N.of32 y)))) eqn:Eout.
   + right;split;[reflexivity|].
     rewrite <- nan_tests_same by (exact (proj1 (N.bits32_range (fp32_mul (N.of32 x) (N.of32 y))))).
     exact Eout.
   + left;reflexivity.
Qed.
Lemma neon_mul_rvv : forall x y, 0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
 RN.nan_eqv (N.nl_fmul x y) (R.rv_fmul x y).
Proof.
 intros x y Hx Hy. eapply RN.nan_eqv_trans; [apply neon_mul_qcp;assumption|].
 pose proof (RN.fp32_mul_nan_eqv (R.of32 x) (R.of32 y)) as H.
 rewrite !RN.bits32_of32 in H by assumption. exact H.
Qed.
(* Reused from W22 LaneBase: proof irrelevance for the decidable validity bit. *)
Lemma SF2B_congr : forall (x y : SpecFloat.spec_float)
 (Hx : @SpecFloat.valid_binary 24 128 x = true) (Hy : @SpecFloat.valid_binary 24 128 y = true),
 x = y -> @BinarySingleNaN.SF2B 24 128 x Hx = @BinarySingleNaN.SF2B 24 128 y Hy.
Proof. intros x y Hx Hy E. subst y. f_equal. apply UIP_dec. apply Bool.bool_dec. Qed.
Lemma qcp_mul_comm : forall x y, fp32_mul x y = fp32_mul y x.
Proof.
 intros x y. unfold fp32_mul, Binary.Bmult.
 destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl.
 all:try reflexivity.
 all:try (rewrite (Bool.xorb_comm sx sy);reflexivity).
 f_equal. apply SF2B_congr.
 rewrite (Bool.xorb_comm sx sy),(Pos.mul_comm mx my),(Z.add_comm ex ey). reflexivity.
Qed.
Lemma neon_mul_swapped_rvv : forall x y, 0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
 RN.nan_eqv (N.nl_fmul y x) (R.rv_fmul x y).
Proof.
 intros x y Hx Hy.
 eapply RN.nan_eqv_trans; [apply neon_mul_qcp;assumption|].
 rewrite qcp_mul_comm.
 pose proof (RN.fp32_mul_nan_eqv (R.of32 x) (R.of32 y)) as H.
 rewrite !RN.bits32_of32 in H by assumption. exact H.
Qed.
Print Assumptions neon_mul_rvv.
Print Assumptions neon_mul_swapped_rvv.
