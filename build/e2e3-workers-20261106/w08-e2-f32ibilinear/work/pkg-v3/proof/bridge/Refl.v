(* Reflexivity of the observation relation: used for the return witness of `equivalent`
   (both kernels produce the same list ib_run). *)
From Coq Require Import List ZArith Reals Lia.
From Flocq Require Import Core IEEE754.Binary.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoSpec Require Import Observation.

Lemma same_value_refl : forall x, same_value x x.
Proof.
  intros x. unfold same_value, fp32_eq, fp32_compare, fp32_isNaN.
  destruct x as [s|s|s pl H|s m e H]; simpl.
  - left. destruct s; reflexivity.
  - left. destruct s; reflexivity.
  - right. split; reflexivity.
  - left. rewrite (Bcompare_correct 24 128 (B754_finite 24 128 s m e H) (B754_finite 24 128 s m e H)) by reflexivity.
    rewrite Rcompare_Eq; reflexivity.
Qed.

Lemma outputs_related_refl : forall l, outputs_related l l.
Proof.
  intros l. unfold outputs_related. induction l; constructor; auto using same_value_refl.
Qed.
