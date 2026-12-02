(* HVX K helper, part 3: the network on window words (hvx_loW / hvx_hiW / hvx_vshuffW), and the layout of one 8x128 step. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma loW_vshuffW : forall a b rt, Zlength a = 128 -> Zlength b = 128 -> hvx_loW (hvx_vshuffW a b rt) = fst (hvx_vshuff a b rt).
Proof.
  intros a b rt Ha Hb. unfold hvx_loW, hvx_vshuffW.
  pose proof (Zlength_vshuff_fst a b rt Ha Hb) as L.
  pose proof (sublist_app_exact1 (fst (hvx_vshuff a b rt)) (snd (hvx_vshuff a b rt))) as E. rewrite L in E. exact E.
Qed.

Lemma hiW_vshuffW : forall a b rt, Zlength a = 128 -> Zlength b = 128 -> hvx_hiW (hvx_vshuffW a b rt) = snd (hvx_vshuff a b rt).
Proof.
  intros a b rt Ha Hb. unfold hvx_hiW, hvx_vshuffW.
  pose proof (Zlength_vshuff_fst a b rt Ha Hb) as L.
  pose proof (Zlength_vshuff_snd a b rt Ha Hb) as L2.
  rewrite (sublist_split_app_r 128 256 128 (fst (hvx_vshuff a b rt)) (snd (hvx_vshuff a b rt))) by lia.
  replace (128 - 128) with 0 by lia. replace (256 - 128) with 128 by lia.
  apply sublist_self. lia.
Qed.

Lemma Zlength_loW_vshuffW : forall a b rt, Zlength a = 128 -> Zlength b = 128 -> Zlength (hvx_loW (hvx_vshuffW a b rt)) = 128.
Proof. intros. apply Zlength_hvx_loW. apply Zlength_hvx_vshuffW; assumption. Qed.
Lemma Zlength_hiW_vshuffW : forall a b rt, Zlength a = 128 -> Zlength b = 128 -> Zlength (hvx_hiW (hvx_vshuffW a b rt)) = 128.
Proof. intros. apply Zlength_hvx_hiW. apply Zlength_hvx_vshuffW; assumption. Qed.

Ltac solveL := match goal with
  | |- Zlength (hvx_loW (hvx_vshuffW _ _ _)) = 128 => apply Zlength_loW_vshuffW; solveL
  | |- Zlength (hvx_hiW (hvx_vshuffW _ _ _)) = 128 => apply Zlength_hiW_vshuffW; solveL
  | |- Zlength (fst (hvx_vshuff _ _ _)) = 128 => apply Zlength_vshuff_fst; solveL
  | |- Zlength (snd (hvx_vshuff _ _ _)) = 128 => apply Zlength_vshuff_snd; solveL
  | |- Zlength ?y = 128 => is_var y; assumption
  end.

(* the network of the source (impl: 16 vshuff on vector pairs), phrased on the word forms the contracts use *)
Definition netW (v0 v1 v2 v3 v4 v5 v6 v7 : list Z) : list (list Z) :=
  let p1_0 := hvx_vshuffW v1 v0 8 in let p1_2 := hvx_vshuffW v3 v2 8 in
  let p1_4 := hvx_vshuffW v5 v4 8 in let p1_6 := hvx_vshuffW v7 v6 8 in
  let a1_0 := hvx_loW p1_0 in let a1_1 := hvx_hiW p1_0 in let a1_2 := hvx_loW p1_2 in let a1_3 := hvx_hiW p1_2 in
  let a1_4 := hvx_loW p1_4 in let a1_5 := hvx_hiW p1_4 in let a1_6 := hvx_loW p1_6 in let a1_7 := hvx_hiW p1_6 in
  let p2_0 := hvx_vshuffW a1_2 a1_0 16 in let p2_1 := hvx_vshuffW a1_3 a1_1 16 in
  let p2_4 := hvx_vshuffW a1_6 a1_4 16 in let p2_5 := hvx_vshuffW a1_7 a1_5 16 in
  let a2_0 := hvx_loW p2_0 in let a2_2 := hvx_hiW p2_0 in let a2_1 := hvx_loW p2_1 in let a2_3 := hvx_hiW p2_1 in
  let a2_4 := hvx_loW p2_4 in let a2_6 := hvx_hiW p2_4 in let a2_5 := hvx_loW p2_5 in let a2_7 := hvx_hiW p2_5 in
  let p3_0 := hvx_vshuffW a2_4 a2_0 32 in let p3_1 := hvx_vshuffW a2_5 a2_1 32 in
  let p3_2 := hvx_vshuffW a2_6 a2_2 32 in let p3_3 := hvx_vshuffW a2_7 a2_3 32 in
  let a3_0 := hvx_loW p3_0 in let a3_4 := hvx_hiW p3_0 in let a3_1 := hvx_loW p3_1 in let a3_5 := hvx_hiW p3_1 in
  let a3_2 := hvx_loW p3_2 in let a3_6 := hvx_hiW p3_2 in let a3_3 := hvx_loW p3_3 in let a3_7 := hvx_hiW p3_3 in
  let p4_0 := hvx_vshuffW a3_1 a3_0 64 in let p4_2 := hvx_vshuffW a3_3 a3_2 64 in
  let p4_4 := hvx_vshuffW a3_5 a3_4 64 in let p4_6 := hvx_vshuffW a3_7 a3_6 64 in
  [hvx_loW p4_0; hvx_hiW p4_0; hvx_loW p4_2; hvx_hiW p4_2; hvx_loW p4_4; hvx_hiW p4_4; hvx_loW p4_6; hvx_hiW p4_6].

Lemma netW_net : forall v0 v1 v2 v3 v4 v5 v6 v7,
  Zlength v0 = 128 -> Zlength v1 = 128 -> Zlength v2 = 128 -> Zlength v3 = 128 ->
  Zlength v4 = 128 -> Zlength v5 = 128 -> Zlength v6 = 128 -> Zlength v7 = 128 ->
  netW v0 v1 v2 v3 v4 v5 v6 v7 = net v0 v1 v2 v3 v4 v5 v6 v7.
Proof.
  intros v0 v1 v2 v3 v4 v5 v6 v7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold netW, net, lo2, hi2. cbv zeta.
  repeat first [ rewrite loW_vshuffW by solveL | rewrite hiW_vshuffW by solveL ].
  reflexivity.
Qed.
