(* Separation-logic array facts used by the entail / return witnesses of the f32-qs8-vcvt RVV kernel proofs. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.
From CvtLanes Require Import LaneBase Chain.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

(* advancing the input cursor by r floats: the consumed prefix grows, the remaining suffix shrinks *)
Lemma input_advance : forall (p : Z) (k r b nb : Z) (A : list fp32),
  0 <= k -> 0 <= r <= b -> k + b = nb -> nb <= Zlength A ->
  FloatArray.full (p + k * sizeof(FLOAT)) b (sublist k nb A) ** FloatArray.full p k (sublist 0 k A)
  |-- FloatArray.full p (k + r) (sublist 0 (k + r) A) **
      FloatArray.full (p + k * sizeof(FLOAT) + r * sizeof(FLOAT)) (b - r) (sublist (k + r) nb A).
Proof.
  intros p k r b nb A Hk Hr Hb HA.
  sep_apply_l_atomic (FloatArray.full_split_to_full (p + k * sizeof(FLOAT)) r b (sublist k nb A)).
  - dump_pre_spatial. lia.
  - rewrite (sublist_sublist (of32 0) A 0 r k nb) by lia.
    rewrite (sublist_sublist (of32 0) A r b k nb) by lia.
    replace (0 + k) with k by lia. replace (r + k) with (k + r) by lia.
    replace (b + k) with nb by lia.
    assert (Hm : FloatArray.full p k (sublist 0 k A) ** FloatArray.full (p + k * sizeof(FLOAT)) r (sublist k (k + r) A)
                 |-- FloatArray.full p (k + r) (sublist 0 (k + r) A)).
    { pose proof (FloatArray.full_merge_to_full p k (k + r) (sublist 0 k A) (sublist k (k + r) A)) as H.
      replace (k + r - k) with r in H by lia.
      rewrite <- (sublist_split 0 (k + r) k A) in H by lia.
      apply H. lia. }
    sep_apply Hm.
    cancel.
Qed.
