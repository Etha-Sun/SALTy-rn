(* Functional semantics of the authorized mask/select repair, using only the
   unified v1.3 operations. This is not yet a C-body correctness theorem. *)
From Coq Require Import ZArith List Bool Lia SpecFloat.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
Import ListNotations.
Local Open Scope Z_scope.

Lemma bcompare_self : forall (x : fp32),
  Binary.Bcompare 24 128 x x =
  if Binary.is_nan 24 128 x then None else Some Eq.
Proof.
  intros [s|s|s p H|s m e H]; destruct s;
  cbn [Binary.Bcompare Binary.B2BSN BinarySingleNaN.Bcompare
       BinarySingleNaN.B2SF SpecFloat.SFcompare Binary.is_nan];
  try rewrite Z.compare_refl; try rewrite Pos.compare_refl; reflexivity.
Qed.

Lemma isnan_bit_view : forall a, 0 <= a < 4294967296 ->
  isnan32 a = Binary.is_nan 24 128 (of32 a).
Proof.
  intros a Ha.
  pose proof (isnan32_fp32_isNaN (of32 a)) as H.
  rewrite bits32_of32 in H by exact Ha.
  unfold fp32_isNaN in H.
  destruct (isnan32 a), (Binary.is_nan 24 128 (of32 a)); intuition congruence.
Qed.

Lemma self_mask_is_nan : forall a, 0 <= a < 4294967296 ->
  rv_fne a a = if isnan32 a then 1 else 0.
Proof.
  intros a Ha. unfold rv_fne,rv_feq.
  rewrite bcompare_self, <- (isnan_bit_view a Ha).
  destruct (isnan32 a); reflexivity.
Qed.

(* One-lane view of exactly the two vmfne and two vmerge calls in the patch.
   The generic operation op is rv_fmin or rv_fmax, not a replacement intrinsic. *)
Definition repaired_lane (op : Z -> Z -> Z) (a b : Z) : Z :=
  Znth 0
    (rv_vmerge_vvm_list 1
      (rv_vmerge_vvm_list 1 [op a b] [b] (rv_vmfne_vv_list 1 [b] [b]))
      [a] (rv_vmfne_vv_list 1 [a] [a])) 0.

Theorem repaired_lane_cases : forall op a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  repaired_lane op a b =
    if isnan32 a then a else if isnan32 b then b else op a b.
Proof.
  intros op a b Ha Hb.
  change ((if rv_fne a a =? 0
           then (if rv_fne b b =? 0 then op a b else b) else a) =
          if isnan32 a then a else if isnan32 b then b else op a b).
  rewrite (self_mask_is_nan a Ha), (self_mask_is_nan b Hb).
  destruct (isnan32 a), (isnan32 b); reflexivity.
Qed.

Definition fixed_min := repaired_lane rv_fmin.
Definition fixed_max := repaired_lane rv_fmax.
Definition fixed_clamp a lo hi := fixed_max (fixed_min a hi) lo.

Lemma fixed_min_choice : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  fixed_min a b = a \/ fixed_min a b = b.
Proof.
  intros a b Ha Hb. unfold fixed_min. rewrite repaired_lane_cases by assumption.
  destruct (isnan32 a) eqn:Na; [auto|].
  destruct (isnan32 b) eqn:Nb; [auto|].
  unfold rv_fmin. rewrite Na,Nb.
  destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|];
  try destruct (sign32 a); auto.
Qed.
Lemma fixed_min_range : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  0 <= fixed_min a b < 4294967296.
Proof. intros a b Ha Hb. destruct (fixed_min_choice a b Ha Hb); lia. Qed.

Theorem fixed_clamp_propagates_nan : forall a lo hi,
  0 <= a < 4294967296 -> 0 <= lo < 4294967296 -> 0 <= hi < 4294967296 ->
  isnan32 a = true \/ isnan32 lo = true \/ isnan32 hi = true ->
  isnan32 (fixed_clamp a lo hi) = true.
Proof.
  intros a lo hi Ha Hl Hh Hnan.
  assert (Hm : 0 <= fixed_min a hi < 4294967296) by now apply fixed_min_range.
  unfold fixed_clamp, fixed_max. rewrite repaired_lane_cases by assumption.
  unfold fixed_min. rewrite repaired_lane_cases by assumption.
  destruct (isnan32 a) eqn:Na; [now rewrite Na|].
  destruct (isnan32 hi) eqn:Nh; [now rewrite Nh|].
  destruct Hnan as [N|[N|N]]; try congruence.
  rewrite N. destruct (isnan32 (rv_fmin a hi)) eqn:Nm; [exact Nm|exact N].
Qed.

Print Assumptions bcompare_self.
Print Assumptions self_mask_is_nan.
Print Assumptions repaired_lane_cases.
Print Assumptions fixed_min_choice.
Print Assumptions fixed_min_range.
Print Assumptions fixed_clamp_propagates_nan.
