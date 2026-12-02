(* VmcMem: separation-logic reshaping of the output array (single mixed array <-> prefix, window, suffix). *)
From Coq Require Import ZArith List Lia Bool String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Require Import Vmc.VmcSpec.

Lemma sublist_sublist' : forall {A : Type} (l : list A) i w n,
  0 <= i -> 0 <= w -> i + w <= n ->
  sublist w (n - i) (sublist i n l) = sublist (i + w) n l.
Proof.
  intros A l i w n Hi Hw Hn. unfold sublist.
  rewrite (firstn_skipn_comm (Z.to_nat (n - i)) (Z.to_nat i) (firstn (Z.to_nat n) l)).
  rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat i + Z.to_nat (n - i)) (Z.to_nat n)) with (Z.to_nat n) by lia.
  rewrite skipn_skipn.
  f_equal. lia.
Qed.

(* cut a window of w cells out of a mixed array (the window may hold anything: it is forgotten) *)
Lemma window_split : forall p n i w (L : list (option fp32)),
  0 <= i -> 0 <= w -> i + w <= n ->
  FloatArray.mixed_full p n L |--
  FloatArray.mixed_full p i (sublist 0 i L) **
  FloatArray.undef_full (p + i * sizeof(FLOAT)) w **
  FloatArray.mixed_full (p + (i + w) * sizeof(FLOAT)) (n - i - w) (sublist (i + w) n L).
Proof.
  intros p n i w L Hi Hw Hn.
  sep_apply (FloatArray.mixed_full_split_to_mixed_full p i n L); [|lia].
  sep_apply (FloatArray.mixed_full_split_to_mixed_full (p + i * sizeof(FLOAT)) w (n - i) (sublist i n L)); [|lia].
  sep_apply (FloatArray.mixed_full_to_undef_full (p + i * sizeof(FLOAT)) w (sublist 0 w (sublist i n L))).
  replace (p + i * sizeof(FLOAT) + w * sizeof(FLOAT)) with (p + (i + w) * sizeof(FLOAT)) by lia.
  replace (n - i - w) with (n - i - w) by lia.
  assert (E : sublist w (n - i) (sublist i n L) = sublist (i + w) n L).
  { apply sublist_sublist'; lia. }
  rewrite E.
  entailer!.
Qed.

(* put a written window (fully defined) back between prefix and suffix *)
Lemma window_merge : forall p n i w (L1 : list (option fp32)) (V : list fp32) (L3 : list (option fp32)),
  0 <= i -> 0 <= w -> i + w <= n ->
  FloatArray.mixed_full p i L1 **
  FloatArray.full (p + i * sizeof(FLOAT)) w V **
  FloatArray.mixed_full (p + (i + w) * sizeof(FLOAT)) (n - i - w) L3 |--
  FloatArray.mixed_full p n (L1 ++ some_all V ++ L3).
Proof.
  intros p n i w L1 V L3 Hi Hw Hn.
  replace (p + (i + w) * sizeof(FLOAT)) with (p + i * sizeof(FLOAT) + w * sizeof(FLOAT)) by lia.
  sep_apply (FloatArray.full_to_mixed_full (p + i * sizeof(FLOAT)) w V).
  sep_apply (FloatArray.mixed_full_merge_to_mixed_full (p + i * sizeof(FLOAT)) w (n - i) (map (@Some fp32) V) L3); [|lia].
  replace (n - i - w) with ((n - i) - w) by lia.
  sep_apply (FloatArray.mixed_full_merge_to_mixed_full p i n L1 (map (@Some fp32) V ++ L3)); [|lia].
  unfold some_all.
  entailer!.
Qed.
