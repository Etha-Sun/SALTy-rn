(* Bias window atoms of the HVX bias-copy helper (copied from the x86 package, no x86 dependency). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From PackwRef Require Import PackwRef PackwK PackwLemmas.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Definition bpre (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.
Definition bpost (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.

Lemma bias_split3 : forall p (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  UIntArray.full p (Zlength Bl) Bl |--
  bpre p s (sublist 0 s Bl) ** UIntArray.full (p + 4 * s + 0 * 4) n (sublist s (s + n) Bl) **
  bpost (p + 4 * s + n * 4) (Zlength Bl - s - n) (sublist (s + n) (Zlength Bl) Bl).
Proof.
  intros p Bl s n Hs Hn Hsn.
  unfold bpre, bpost.
  pose proof (UIntArray.full_split_to_full p s (Zlength Bl) Bl ltac:(lia)) as H1.
  rewrite sizeof_uint in H1.
  sep_apply H1.
  pose proof (UIntArray.full_split_to_full (p + s * 4) n (Zlength Bl - s) (sublist s (Zlength Bl) Bl) ltac:(lia)) as H2.
  rewrite sizeof_uint in H2.
  sep_apply H2.
  rewrite (Zsublist_Zsublist n (Zlength Bl) 0 s Bl) by lia.
  rewrite (Zsublist_Zsublist (Zlength Bl - s) (Zlength Bl) n s Bl) by lia.
  replace (0 + s) with s by lia. replace (n + s) with (s + n) by lia. replace (Zlength Bl - s + s) with (Zlength Bl) by lia.
  replace (p + 4 * s + 0 * 4) with (p + s * 4) by lia.
  replace (p + 4 * s + n * 4) with (p + s * 4 + n * 4) by lia.
  entailer!.
Qed.

Lemma sub3 : forall (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  sublist 0 s Bl ++ sublist s (s + n) Bl ++ sublist (s + n) (Zlength Bl) Bl = Bl.
Proof.
  intros Bl s n Hs Hn Hl.
  rewrite app_assoc.
  rewrite <- (sublist_split 0 (s + n) s Bl) by lia.
  rewrite <- (sublist_split 0 (Zlength Bl) (s + n) Bl) by lia.
  apply sublist_self. reflexivity.
Qed.

Lemma bias_merge3 : forall p (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  bpre p s (sublist 0 s Bl) ** UIntArray.full (p + 4 * s + 0 * 4) n (sublist s (s + n) Bl) **
  bpost (p + 4 * s + n * 4) (Zlength Bl - s - n) (sublist (s + n) (Zlength Bl) Bl)
  |-- UIntArray.full p (Zlength Bl) Bl.
Proof.
  intros p Bl s n Hs Hn Hsn.
  unfold bpre, bpost.
  pose proof (UIntArray.full_merge_to_full p s (s + n) (sublist 0 s Bl) (sublist s (s + n) Bl) ltac:(lia)) as H1.
  rewrite sizeof_uint in H1. replace (s + n - s) with n in H1 by lia.
  replace (p + 4 * s + 0 * 4) with (p + s * 4) by lia.
  sep_apply H1.
  pose proof (UIntArray.full_merge_to_full p (s + n) (Zlength Bl) (sublist 0 s Bl ++ sublist s (s + n) Bl) (sublist (s + n) (Zlength Bl) Bl) ltac:(lia)) as H2.
  rewrite sizeof_uint in H2. replace (Zlength Bl - (s + n)) with (Zlength Bl - s - n) in H2 by lia.
  replace (p + 4 * s + n * 4) with (p + (s + n) * 4) by lia.
  rewrite <- app_assoc in H2. rewrite (sub3 Bl s n ltac:(lia) ltac:(lia) ltac:(lia)) in H2.
  exact H2.
Qed.
