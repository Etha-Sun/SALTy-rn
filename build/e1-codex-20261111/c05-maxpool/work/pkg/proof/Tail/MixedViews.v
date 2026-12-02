From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Definition c05_gap (A P : list fp32) : list (option fp32) :=
  some_all A ++ [None] ++ some_all P ++ [None].

(* Normalize the library's total-length/split-point interface once. Callers
   then use segment lengths directly, without matching expressions m-n. *)
Lemma c05_mixed_append : forall p n m S T, 0 <= n -> 0 <= m ->
  FloatArray.mixed_full p n S ** FloatArray.mixed_full (p+4*n) m T |--
  FloatArray.mixed_full p (n+m) (S++T).
Proof.
  intros p n m S T Hn Hm.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p n (n+m) S T ltac:(lia)) as H.
  replace (n+m-n) with m in H by lia.
  unfold StoreFloatAsElement.sizeA in H. change (sizeof(FLOAT)) with 4 in H.
  replace (p+n*4) with (p+4*n) in H by lia. exact H.
Qed.

Lemma c05_prefix13_join : forall p L,
  FloatArray.full p 1 L ** FloatArray.undef_full (p+4) 3 |--
  FloatArray.mixed_full p 4 (some_pre L 3).
Proof.
  intros p xs. eapply derivable1_trans with
    (FloatArray.mixed_full p 1 (some_all xs) **
     FloatArray.mixed_full (p+4) 3 (repeat (@None fp32) (Z.to_nat 3))).
  - apply derivable1_sepcon_mono.
    + apply FloatArray.full_to_mixed_full.
    + apply FloatArray.undef_full_to_mixed_full.
  - unfold some_pre. apply (c05_mixed_append p 1 3 (some_all xs) (repeat None (Z.to_nat 3))); lia.
Qed.

Lemma c05_gap_join : forall p A P,
  FloatArray.full p 1 A ** FloatArray.undef_full (p+4) 1 **
  FloatArray.full (p+8) 1 P ** FloatArray.undef_full (p+12) 1 |--
  “ Zlength A = 1 ” && “ Zlength P = 1 ” && FloatArray.mixed_full p 4 (c05_gap A P).
Proof.
  intros. prop_apply FloatArray.full_Zlength. Intros.
  prop_apply (FloatArray.full_Zlength (p+8)). Intros.
  sep_apply (FloatArray.full_to_mixed_full p 1 A).
  sep_apply (FloatArray.full_to_mixed_full (p+8) 1 P).
  sep_apply (FloatArray.undef_full_to_mixed_full (p+4) 1).
  sep_apply (FloatArray.undef_full_to_mixed_full (p+12) 1).
  pose proof (c05_mixed_append p 1 1 (some_all A) [None] ltac:(lia) ltac:(lia)) as H1.
  pose proof (c05_mixed_append (p+8) 1 1 (some_all P) [None] ltac:(lia) ltac:(lia)) as H2.
  pose proof (c05_mixed_append p 2 2 (some_all A ++ [None]) (some_all P ++ [None]) ltac:(lia) ltac:(lia)) as H3.
  change (FloatArray.mixed_full p 1 (some_all A) ** FloatArray.mixed_full (p+4) 1 [None] |--
    FloatArray.mixed_full p 2 (some_all A ++ [None])) in H1.
  change (FloatArray.mixed_full (p+8) 1 (some_all P) ** FloatArray.mixed_full (p+8+4) 1 [None] |--
    FloatArray.mixed_full (p+8) 2 (some_all P ++ [None])) in H2.
  change (FloatArray.mixed_full p 2 (some_all A ++ [None]) ** FloatArray.mixed_full (p+8) 2 (some_all P ++ [None]) |--
    FloatArray.mixed_full p 4 ((some_all A ++ [None]) ++ (some_all P ++ [None]))) in H3.
  replace (p+8+4) with (p+12) in H2 by lia.
  assert (E : ((some_all A ++ [None]) ++ (some_all P ++ [None])) = c05_gap A P).
  { unfold c05_gap. repeat rewrite app_assoc. reflexivity. }
  rewrite E in H3.
  fold (some_all A). fold (some_all P).
  change (repeat (@None fp32) (Z.to_nat 1)) with ([@None fp32]).
  sep_apply H1. sep_apply H2. sep_apply H3.
  entailer!.
Qed.

Lemma c05_gap_split : forall p A P, Zlength A = 1 -> Zlength P = 1 ->
  FloatArray.mixed_full p 4 (c05_gap A P) |--
  FloatArray.full p 1 A ** FloatArray.undef_full (p+4) 1 **
  FloatArray.full (p+8) 1 P ** FloatArray.undef_full (p+12) 1.
Proof.
  intros p A P HA HP.
  unfold c05_gap, some_all.
  destruct A as [|a A]; destruct P as [|b P]; simpl in HA,HP; try (rewrite Zlength_correct in *; simpl in *; lia).
  assert (A = []) by (apply length_zero_iff_nil; rewrite Zlength_correct in HA; simpl in HA; lia).
  assert (P = []) by (apply length_zero_iff_nil; rewrite Zlength_correct in HP; simpl in HP; lia).
  subst A P. cbn [app map].
  unfold FloatArray.mixed_full, FloatArray.full, FloatArray.undef_full,
    store_array, store_undef_array.
  simpl. unfold FloatArray.mixedstoreA, StoreFloatAsElement.storeA, StoreFloatAsElement.undefstoreA.
  csimpl. entailer!. all: rewrite ?Z.add_0_r; entailer!.
Qed.

Print Assumptions c05_mixed_append.
Print Assumptions c05_prefix13_join.
Print Assumptions c05_gap_join.
Print Assumptions c05_gap_split.
