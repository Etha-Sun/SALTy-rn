Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From PreluSpec Require Import PreluSpec AvxChar.
From VektoSpec Require Import observation.
From PreluBrStrat Require Import avx_char_strategy_goal avx_char_strategy_proof.
From PreluBridge Require Import flat_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma join_tail16 : forall (L : list Z) b,
  0 <= b -> Zlength L = b + 16 -> sublist 0 b L ++ sublist b (b + 16) L = L.
Proof.
  intros. rewrite <- sublist_split by lia. apply sublist_self. lia.
Qed.

Lemma split_tail16 : forall p b (LL : list Z),
  0 <= b -> CharArray.full p (b + 16) LL |--
  CharArray.full p b (sublist 0 b LL) ** CharArray.full (p + b) 16 (sublist b (b + 16) LL).
Proof.
  intros. sep_apply (CharArray.full_split_to_full p b (b + 16) LL); [ | lia ].
  rewrite sizeof_char, Z.mul_1_r.
  replace (b + 16 - b) with 16 by lia.
  entailer!.
Qed.

Lemma int8_sublist : forall (LL : list Z) lo hi, int8_list LL -> int8_list (sublist lo hi LL).
Proof.
  intros LL lo hi H. unfold int8_list, sublist in *.
  rewrite <- (firstn_skipn (Z.to_nat hi) LL) in H. apply Forall_app in H. destruct H as [H _].
  rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) LL)) in H. apply Forall_app in H. destruct H as [_ H].
  exact H.
Qed.

Ltac bfin := first [ assumption | apply Z.rem_1_r | (apply int8_sublist; assumption) | (unfold int8_list; constructor)
                   | (rewrite Zlength_sublist by lia; lia) | lia ].

Module Checked_flat : flat_goal.VC_Correct.
Include CheckedAvxChar.
