From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import FloatLib.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Binary.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
Local Open Scope Z_scope.
Lemma bsn_mul_comm : forall x y,
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE x y =
 @BinarySingleNaN.Bmult 24 128 eq_refl eq_refl mode_NE y x.
Proof.
 intros x y. apply BinarySingleNaN.B2SF_inj.
 destruct x; destruct y; cbn [BinarySingleNaN.Bmult]; try reflexivity;
 try (rewrite Bool.xorb_comm; reflexivity).
 rewrite !BinarySingleNaN.B2SF_SF2B.
 cbn. rewrite Bool.xorb_comm, Pos.mul_comm, Z.add_comm. reflexivity.
Qed.
Lemma fp32_mul_comm : forall x y, fp32_mul x y = fp32_mul y x.
Proof.
 intros x y. unfold fp32_mul, Binary.Bmult.
 rewrite bsn_mul_comm. reflexivity.
Qed.
Lemma fp32_mul_nan_l : forall x y,
  Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof.
  intros x y H. destruct x; simpl in H; try discriminate.
  destruct y; reflexivity.
Qed.
Lemma fp32_mul_nan_r : forall x y,
  Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof. intros. rewrite fp32_mul_comm. apply fp32_mul_nan_l; assumption. Qed.
Lemma isnan_equiv : forall z, 0 <= z < 4294967296 -> isnan32 z = isnan z.
Proof. intros. unfold isnan32. apply isnan_arith; assumption. Qed.
Lemma neon_mul_qcp : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
  nan_eqv (nl_fmul x y) (bits32 (fp32_mul (of32 x) (of32 y))).
Proof.
  intros x y Hx Hy. unfold nl_fmul, nl_fbin, nl_procnan.
  assert (Nx : isnan x = true -> isnan32 (bits32 (fp32_mul (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_mul_nan_l. apply nan_of32; lia || assumption. }
  assert (Ny : isnan y = true -> isnan32 (bits32 (fp32_mul (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_mul_nan_r. apply nan_of32; lia || assumption. }
  destruct (issnan x) eqn:Sx.
  - unfold issnan in Sx. apply andb_true_iff in Sx. destruct Sx as [Nx' _].
    right. split; [rewrite isnan_equiv; [apply isnan_quiet; assumption | ] | apply Nx; auto].
    unfold quiet. destruct (fman x <? 4194304) eqn:E; [|exact Hx].
    apply Z.ltb_lt in E. unfold fman in E.
    pose proof (Z.div_mod x 8388608 ltac:(lia)).
    apply isnan_fields in Nx'. destruct Nx' as [He Hm].
    pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/8388608) 256 ltac:(lia)).
    split; [lia|].
    assert (x/8388608 < 512) by lia. lia.
  - destruct (issnan y) eqn:Sy.
    + unfold issnan in Sy. apply andb_true_iff in Sy. destruct Sy as [Ny' _].
      right. split; [|apply Ny;auto].
      (* Convert the quieted payload through the field-based NaN predicate. *)
      apply (proj2 (isnan32_fields (quiet y) ltac:(unfold quiet; destruct (fman y <? 4194304); lia))).
      pose proof (isnan_quiet y Hy Ny') as Q. apply isnan_fields in Q. destruct Q as [He Hm].
      split; [exact He|]. pose proof (Z.mod_pos_bound (quiet y) 8388608 ltac:(lia)); lia.
    + destruct (isnan x) eqn:Ex.
      * right; split; [rewrite isnan_equiv by assumption; assumption | apply Nx; auto].
      * destruct (isnan y) eqn:Ey.
        -- right; split; [rewrite isnan_equiv by assumption; assumption | apply Ny; auto].
        -- destruct (isnan (bits32 (fp32_mul (of32 x) (of32 y)))) eqn:Er.
           ++ right; split; [reflexivity|rewrite isnan_equiv by apply bits32_range; assumption].
           ++ left; reflexivity.
Qed.
