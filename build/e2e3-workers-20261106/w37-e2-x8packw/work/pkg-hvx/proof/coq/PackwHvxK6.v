(* HVX K helper, part 6: glue lemmas used directly by the hand proofs. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3 PackwHvxK4 PackwHvxK5.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma win_s8' : forall X o C idx, bytes_ok X -> idx = o + C -> 0 <= idx -> idx + 128 <= Zlength X ->
  hvx_load_s8 (hvx_store_s8 X) idx = win X o C.
Proof. intros X o C idx H E Hi Hl. subst idx. unfold win. apply win_s8; assumption. Qed.

Lemma uc_slots8z : forall x R, 0 <= R ->
  UCharArray.undef_full (x + 0 * 1) (64 + R) |--
  UCharArray.undef_full (x + 0 * 1) 8 ** UCharArray.undef_full (x + 8 * 1) 8 ** UCharArray.undef_full (x + 16 * 1) 8 ** UCharArray.undef_full (x + 24 * 1) 8 **
  UCharArray.undef_full (x + 32 * 1) 8 ** UCharArray.undef_full (x + 40 * 1) 8 ** UCharArray.undef_full (x + 48 * 1) 8 ** UCharArray.undef_full (x + 56 * 1) 8 **
  UCharArray.undef_full (x + 64 * 1) R.
Proof. intros x R HR. assert (E : x + 0 * 1 = x) by lia. rewrite E at 1. apply uc_slots8. exact HR. Qed.
