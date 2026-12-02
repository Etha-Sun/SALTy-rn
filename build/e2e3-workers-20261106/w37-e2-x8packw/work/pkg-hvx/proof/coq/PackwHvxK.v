(* Lemmas about the HVX K helper: view conversions (signed / unsigned byte cells), arithmetic of the loop counters, merge of the output slots. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Coq.Logic.FunctionalExtensionality.
From VektoRvv Require Import RvvModel RvvArray.
From HvxLib Require Import HvxModel HvxMem HvxExt.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwKern.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma mod128_mod8 : forall a, a mod 128 = 0 -> a mod 8 = 0.
Proof.
  intros a H. pose proof (Z.div_mod a 128 ltac:(lia)) as D.
  replace a with (8 * (16 * (a / 128))) by lia. rewrite Z.mul_comm. apply Z.mod_mul. lia.
Qed.

Lemma uc_undef_c : forall x n, UCharArray.undef_full x n |-- CharArray.undef_full x n.
Proof.
  intros x n. unfold UCharArray.undef_full, CharArray.undef_full.
  assert (E : (fun (x0 : addr) (lo : Z) => (x0 + lo * sizeof ( UCHAR )) # UChar |->_) = (fun (x0 : addr) (lo : Z) => (x0 + lo * sizeof ( CHAR )) # Char |->_)).
  { apply functional_extensionality; intro x0. apply functional_extensionality; intro lo.
    rewrite sizeof_uchar, sizeof_char. reflexivity. }
  rewrite E. apply derivable1_refl.
Qed.

Lemma c_undef_uc : forall x n, CharArray.undef_full x n |-- UCharArray.undef_full x n.
Proof.
  intros x n. unfold UCharArray.undef_full, CharArray.undef_full.
  assert (E : (fun (x0 : addr) (lo : Z) => (x0 + lo * sizeof ( UCHAR )) # UChar |->_) = (fun (x0 : addr) (lo : Z) => (x0 + lo * sizeof ( CHAR )) # Char |->_)).
  { apply functional_extensionality; intro x0. apply functional_extensionality; intro lo.
    rewrite sizeof_uchar, sizeof_char. reflexivity. }
  rewrite E. apply derivable1_refl.
Qed.

Lemma uc_undef_split : forall x n R m, 0 <= n -> 0 <= R -> m = n + R ->
  UCharArray.undef_full x m |-- UCharArray.undef_full x n ** UCharArray.undef_full (x + n * 1) R.
Proof.
  intros x n R m Hn HR Hm. subst m.
  pose proof (UCharArray.undef_full_split_to_undef_full x n (n + R) ltac:(lia)) as H.
  rewrite sizeof_uchar in H. replace (n + R - n) with R in H by lia. exact H.
Qed.

Lemma uc_undef_split' : forall x n R m y, 0 <= n -> 0 <= R -> m = n + R -> y = x + n * 1 ->
  UCharArray.undef_full x m |-- UCharArray.undef_full x n ** UCharArray.undef_full y R.
Proof. intros. subst y. apply uc_undef_split; assumption. Qed.

(* the eight 8-byte slots of the 8x8 step *)
Lemma uc_slots8 : forall x R, 0 <= R ->
  UCharArray.undef_full x (64 + R) |--
  UCharArray.undef_full (x + 0 * 1) 8 ** UCharArray.undef_full (x + 8 * 1) 8 ** UCharArray.undef_full (x + 16 * 1) 8 ** UCharArray.undef_full (x + 24 * 1) 8 **
  UCharArray.undef_full (x + 32 * 1) 8 ** UCharArray.undef_full (x + 40 * 1) 8 ** UCharArray.undef_full (x + 48 * 1) 8 ** UCharArray.undef_full (x + 56 * 1) 8 **
  UCharArray.undef_full (x + 64 * 1) R.
Proof.
  intros x R HR.
  sep_apply (uc_undef_split' x 8 (56 + R) (64 + R) (x + 8 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 8 * 1) 8 (48 + R) (56 + R) (x + 16 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 16 * 1) 8 (40 + R) (48 + R) (x + 24 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 24 * 1) 8 (32 + R) (40 + R) (x + 32 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 32 * 1) 8 (24 + R) (32 + R) (x + 40 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 40 * 1) 8 (16 + R) (24 + R) (x + 48 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 48 * 1) 8 (8 + R) (16 + R) (x + 56 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 56 * 1) 8 R (8 + R) (x + 64 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (x + 0 * 1) with x by lia.
  entailer!.
Qed.

(* the eight 128-byte slots of the 8x128 step, as signed-byte (char) cells *)
Lemma c_slots128 : forall x R, 0 <= R ->
  UCharArray.undef_full x (1024 + R) |--
  CharArray.undef_full (x + 0 * 1) 128 ** CharArray.undef_full (x + 128 * 1) 128 ** CharArray.undef_full (x + 256 * 1) 128 ** CharArray.undef_full (x + 384 * 1) 128 **
  CharArray.undef_full (x + 512 * 1) 128 ** CharArray.undef_full (x + 640 * 1) 128 ** CharArray.undef_full (x + 768 * 1) 128 ** CharArray.undef_full (x + 896 * 1) 128 **
  UCharArray.undef_full (x + 1024 * 1) R.
Proof.
  intros x R HR.
  sep_apply (uc_undef_split' x 128 (896 + R) (1024 + R) (x + 128 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 128 * 1) 128 (768 + R) (896 + R) (x + 256 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 256 * 1) 128 (640 + R) (768 + R) (x + 384 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 384 * 1) 128 (512 + R) (640 + R) (x + 512 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 512 * 1) 128 (384 + R) (512 + R) (x + 640 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 640 * 1) 128 (256 + R) (384 + R) (x + 768 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 768 * 1) 128 (128 + R) (256 + R) (x + 896 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_undef_split' (x + 896 * 1) 128 R (128 + R) (x + 1024 * 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (x + 0 * 1) with x by lia.
  sep_apply (uc_undef_c x 128). sep_apply (uc_undef_c (x + 128 * 1) 128). sep_apply (uc_undef_c (x + 256 * 1) 128). sep_apply (uc_undef_c (x + 384 * 1) 128).
  sep_apply (uc_undef_c (x + 512 * 1) 128). sep_apply (uc_undef_c (x + 640 * 1) 128). sep_apply (uc_undef_c (x + 768 * 1) 128). sep_apply (uc_undef_c (x + 896 * 1) 128).
  entailer!.
Qed.
