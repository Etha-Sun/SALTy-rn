(* Lemmas about the HVX K helper, part 2: view conversions of full arrays, byte-range facts, net on windows. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Coq.Logic.FunctionalExtensionality.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma hvx_s8_signed : forall v, 0 <= v < 256 -> signed_last_nbits v 8 = hvx_s8 v.
Proof.
  intros v H. unfold signed_last_nbits, hvx_s8. rewrite Z.mod_small by lia.
  change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
  destruct (v <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

Lemma uc_rec_to_c : forall (l : list Z) x lo hi,
  Forall (fun v => 0 <= v < 256) l ->
  store_array_rec StoreUCharAsElement.storeA x lo hi l |-- store_array_rec StoreCharAsElement.storeA x lo hi (map hvx_s8 l).
Proof.
  induction l; intros x lo hi HF; simpl store_array_rec.
  - apply derivable1_refl.
  - inversion HF; subst. simpl map. simpl store_array_rec.
    unfold StoreUCharAsElement.storeA, StoreCharAsElement.storeA.
    rewrite sizeof_uchar, sizeof_char.
    sep_apply (store_uchar_cast (x + lo * 1) a).
    rewrite hvx_s8_signed by assumption.
    sep_apply (IHl x (lo + 1) hi H2).
    entailer!.
Qed.

Lemma uc_full_to_c : forall x n (l : list Z),
  UCharArray.full x n l |-- CharArray.full x n (hvx_store_s8 l).
Proof.
  intros. unfold CharArray.full.
  prop_apply (uc_full_facts x n l). Intros.
  match goal with H : Forall _ l /\ _ |- _ => destruct H as [H _]; unfold UCharArray.full, store_array; unfold hvx_store_s8; apply (uc_rec_to_c l x 0 n H) end.
Qed.

Lemma c_rec_to_uc : forall (l : list Z) x lo hi,
  store_array_rec StoreCharAsElement.storeA x lo hi l |-- store_array_rec StoreUCharAsElement.storeA x lo hi (map (fun v => v mod 256) l).
Proof.
  induction l; intros x lo hi; simpl store_array_rec.
  - apply derivable1_refl.
  - simpl map. simpl store_array_rec.
    unfold StoreUCharAsElement.storeA, StoreCharAsElement.storeA.
    rewrite sizeof_uchar, sizeof_char.
    sep_apply (store_char_cast (x + lo * 1) a).
    sep_apply (IHl x (lo + 1) hi).
    unfold unsigned_last_nbits. change (2 ^ 8) with 256.
    entailer!.
Qed.

Lemma c_full_to_uc : forall x n (l : list Z),
  CharArray.full x n l |-- UCharArray.full x n (map (fun v => v mod 256) l).
Proof.
  intros. unfold CharArray.full, UCharArray.full, store_array. apply c_rec_to_uc.
Qed.

Lemma s8_mod : forall v, 0 <= v < 256 -> (hvx_s8 v) mod 256 = v.
Proof.
  intros v H. unfold hvx_s8. destruct (v <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E].
  - apply Z.mod_small. lia.
  - replace (v - 256) with (v + (-1) * 256) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma map_s8_mod : forall l, Forall (fun v => 0 <= v < 256) l -> map (fun v => v mod 256) (hvx_store_s8 l) = l.
Proof.
  intros l H. unfold hvx_store_s8. rewrite map_map. induction H; simpl; [reflexivity|].
  rewrite s8_mod by assumption. f_equal. exact IHForall.
Qed.

Lemma c_full_to_uc_s8 : forall x n (l : list Z), Forall (fun v => 0 <= v < 256) l ->
  CharArray.full x n (hvx_store_s8 l) |-- UCharArray.full x n l.
Proof.
  intros x n l H. sep_apply (c_full_to_uc x n (hvx_store_s8 l)). rewrite (map_s8_mod l H). entailer!.
Qed.

Lemma bytes_znth : forall X i, bytes_ok X -> 0 <= Znth i X 0 < 256.
Proof.
  intros X i H. unfold bytes_ok in H. unfold Znth.
  destruct (nth_in_or_default (Z.to_nat i) X 0) as [Hi|Hi].
  - rewrite Forall_forall in H. apply H. exact Hi.
  - rewrite Hi. lia.
Qed.

Lemma pack_k8_range : forall kc X o0 o1 o2 o3 o4 o5 o6 o7, bytes_ok X -> Forall (fun v => 0 <= v < 256) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7).
Proof.
  intros. unfold pack_k8, zgen. rewrite Forall_forall. intros v Hv. apply in_map_iff in Hv. destruct Hv as [p [Hp _]].
  subst v. destruct (_ <? _); [ apply bytes_znth; assumption | lia ].
Qed.

Lemma c_slots128z : forall x R, 0 <= R ->
  UCharArray.undef_full (x + 0 * 1) (1024 + R) |--
  CharArray.undef_full (x + 0 * 1) 128 ** CharArray.undef_full (x + 128 * 1) 128 ** CharArray.undef_full (x + 256 * 1) 128 ** CharArray.undef_full (x + 384 * 1) 128 **
  CharArray.undef_full (x + 512 * 1) 128 ** CharArray.undef_full (x + 640 * 1) 128 ** CharArray.undef_full (x + 768 * 1) 128 ** CharArray.undef_full (x + 896 * 1) 128 **
  UCharArray.undef_full (x + 1024 * 1) R.
Proof. intros x R HR. assert (E : x + 0 * 1 = x) by lia. rewrite E at 1. apply c_slots128. exact HR. Qed.
