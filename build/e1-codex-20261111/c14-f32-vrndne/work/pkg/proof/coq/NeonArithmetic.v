From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C14 Require Import MagicReal MagicBinary MagicSwap BitsBridge.
Open Scope R_scope.
Local Instance precision24_positive : Prec_gt_0 24.
Proof. unfold Prec_gt_0. lia. Qed.

Definition magic_plus (sw : bool) (x : fp32) := if sw then fp32_add magic32 x else fp32_add x magic32.
Definition magic_result (sw : bool) (x : fp32) := fp32_sub (magic_plus sw x) magic32.

Lemma magic_plus_finite : forall sw x,
  Binary.is_finite 24 128 x = true -> 0 <= Binary.B2R 24 128 x <= 8388608 ->
  Binary.is_finite 24 128 (magic_plus sw x) = true.
Proof.
  intros sw x Hf Hx.
  pose proof (magic_add_real_closed (Binary.B2R 24 128 x) Hx) as Hr.
  pose proof (nearest_even_magic_range (Binary.B2R 24 128 x) Hx) as Hz.
  assert (HzR : 0 <= IZR (ZnearestE (Binary.B2R 24 128 x)) <= 8388608).
  { split; apply IZR_le; lia. }
  assert (Hb : Rabs (round radix2 (FLT_exp (-149) 24) ZnearestE
    (Binary.B2R 24 128 x + 8388608)) < bpow radix2 128).
  { rewrite Rabs_pos_eq by lra. pose proof binary32_limit. lra. }
  destruct sw; unfold magic_plus.
  - pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan
      mode_NE magic32 x magic32_finite Hf) as H.
    rewrite magic32_real, Rplus_comm in H. rewrite Rlt_bool_true in H by exact Hb.
    exact (proj1 (proj2 H)).
  - pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan
      mode_NE x magic32 Hf magic32_finite) as H.
    rewrite magic32_real in H. rewrite Rlt_bool_true in H by exact Hb.
    exact (proj1 (proj2 H)).
Qed.

Lemma magic_result_correct : forall sw x,
  Binary.is_finite 24 128 x = true -> 0 <= Binary.B2R 24 128 x <= 8388608 ->
  Binary.B2R 24 128 (magic_result sw x) = IZR (ZnearestE (Binary.B2R 24 128 x)) /\
  Binary.is_finite 24 128 (magic_result sw x) = true.
Proof.
  intros sw x Hf Hx. destruct sw; unfold magic_result, magic_plus.
  - apply binary32_magic_add_sub_swap; assumption.
  - apply binary32_magic_add_sub; assumption.
Qed.

Lemma finite_bits_notnan : forall x,
  Binary.is_finite 24 128 x = true -> isnan (bits32 x) = false.
Proof.
  intros x H. destruct (isnan (bits32 x)) eqn:E; [|reflexivity].
  apply isnan_is_nan_iff in E. destruct x; discriminate.
Qed.

Lemma finite_code_notnan : forall u,
  (0 <= u < 4294967296)%Z -> Binary.is_finite 24 128 (of32 u) = true -> isnan u = false.
Proof.
  intros u Hu Hf. pose proof (finite_bits_notnan (of32 u) Hf) as H.
  rewrite bits32_of32 in H by assumption. exact H.
Qed.

Lemma finite_fbin_correct : forall f u v,
  (0 <= u < 4294967296)%Z -> (0 <= v < 4294967296)%Z ->
  Binary.is_finite 24 128 (of32 u) = true ->
  Binary.is_finite 24 128 (of32 v) = true ->
  Binary.is_finite 24 128 (f (of32 u) (of32 v)) = true ->
  nl_fbin f u v = bits32 (f (of32 u) (of32 v)).
Proof.
  intros f u v Hu Hv Hfu Hfv Hfr. apply nl_fbin_nonnan.
  - apply finite_code_notnan; assumption.
  - apply finite_code_notnan; assumption.
  - apply finite_bits_notnan. assumption.
Qed.

Definition neon_magic_bits (sw : bool) (u : Z) :=
  nl_fsub (if sw then nl_fadd 1258291200 u else nl_fadd u 1258291200) 1258291200.

Lemma neon_magic_bits_correct : forall sw u,
  (0 <= u <= 1258291200)%Z ->
  neon_magic_bits sw u = bits32 (magic_result sw (of32 u)).
Proof.
  intros sw u Hu. destruct (small_code_finite_real u Hu) as [Hf Hr].
  pose proof (magic_plus_finite sw (of32 u) Hf Hr) as HP.
  pose proof (magic_result_correct sw (of32 u) Hf Hr) as [Hrr HF].
  assert (HA : (if sw then nl_fadd 1258291200 u else nl_fadd u 1258291200) =
    bits32 (magic_plus sw (of32 u))).
  { destruct sw; unfold magic_plus in *; unfold nl_fadd;
    apply finite_fbin_correct; try assumption; try lia; exact magic32_finite. }
  unfold neon_magic_bits. rewrite HA. unfold nl_fsub.
  rewrite finite_fbin_correct.
  - rewrite of32_bits32. reflexivity.
  - apply bits32_range.
  - lia.
  - rewrite of32_bits32. exact HP.
  - exact magic32_finite.
  - rewrite of32_bits32. exact HF.
Qed.
