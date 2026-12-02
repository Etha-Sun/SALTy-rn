(* HVX K helper, part 5: the 8x128 step as a single separation-logic lemma. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3 PackwHvxK4.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma Forall_sublist_byte : forall (l : list Z) lo hi, Forall (fun v => 0 <= v < 256) l -> 0 <= lo <= hi -> hi <= Zlength l ->
  Forall (fun v => 0 <= v < 256) (sublist lo hi l).
Proof.
  intros l lo hi H Hl Hh. apply Forall_of_Znth. intros i Hi.
  rewrite Zlength_sublist in Hi by lia. rewrite Znth_sublist by lia.
  rewrite Forall_forall in H. apply H. unfold Znth. apply nth_In.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia.
Qed.

Ltac solveN := match goal with
  | |- Zlength (fst (hvx_vshuff _ _ _)) = 128 => apply Zlength_vshuff_fst; solveN
  | |- Zlength (snd (hvx_vshuff _ _ _)) = 128 => apply Zlength_vshuff_snd; solveN
  | |- Zlength ?y = 128 => is_var y; assumption
  end.

Lemma Zlength_net_nth : forall v0 v1 v2 v3 v4 v5 v6 v7 i,
  Zlength v0 = 128 -> Zlength v1 = 128 -> Zlength v2 = 128 -> Zlength v3 = 128 ->
  Zlength v4 = 128 -> Zlength v5 = 128 -> Zlength v6 = 128 -> Zlength v7 = 128 ->
  (i < 8)%nat -> Zlength (nth i (net v0 v1 v2 v3 v4 v5 v6 v7) []) = 128.
Proof.
  intros v0 v1 v2 v3 v4 v5 v6 v7 i H0 H1 H2 H3 H4 H5 H6 H7 Hi.
  unfold net, lo2, hi2. cbv zeta.
  assert (Hi' : i = 0%nat \/ i = 1%nat \/ i = 2%nat \/ i = 3%nat \/ i = 4%nat \/ i = 5%nat \/ i = 6%nat \/ i = 7%nat) by lia.
  destruct Hi' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; cbn [nth]; solveN.
Qed.

Lemma k128_step : forall X kc o0 o1 o2 o3 o4 o5 o6 o7 C pp x d L A0 A1 A2 A3 A4 A5 A6 A7,
  bytes_ok X -> 0 <= C -> C mod 8 = 0 -> C + 128 <= kc ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  d = 8 * C -> x = pp + d * 1 -> L = sublist 0 d (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) ->
  A0 = nth 0 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A1 = nth 2 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A2 = nth 4 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A3 = nth 6 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A4 = nth 1 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A5 = nth 3 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A6 = nth 5 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  A7 = nth 7 (netW (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) [] ->
  out_pfx pp d L **
  CharArray.full (x + 896 * 1) 128 (hvx_store_s8 A7) ** CharArray.full (x + 768 * 1) 128 (hvx_store_s8 A6) ** CharArray.full (x + 640 * 1) 128 (hvx_store_s8 A5) ** CharArray.full (x + 512 * 1) 128 (hvx_store_s8 A4) **
  CharArray.full (x + 384 * 1) 128 (hvx_store_s8 A3) ** CharArray.full (x + 256 * 1) 128 (hvx_store_s8 A2) ** CharArray.full (x + 128 * 1) 128 (hvx_store_s8 A1) ** CharArray.full (x + 0 * 1) 128 (hvx_store_s8 A0)
  |-- out_pfx pp (d + 1024) (sublist 0 (d + 1024) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7)).
Proof.
  intros X kc o0 o1 o2 o3 o4 o5 o6 o7 C pp x d L A0 A1 A2 A3 A4 A5 A6 A7 HX HC HC8 HCk Ho Hd Hx HL HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) in *.
  assert (Hw : forall oi, In oi offs -> Zlength (win X oi C) = 128).
  { intros oi Hin. destruct (Ho oi Hin). apply Zlength_win; lia. }
  assert (I0 : In o0 offs) by (unfold offs; simpl; tauto). assert (I1 : In o1 offs) by (unfold offs; simpl; tauto).
  assert (I2 : In o2 offs) by (unfold offs; simpl; tauto). assert (I3 : In o3 offs) by (unfold offs; simpl; tauto).
  assert (I4 : In o4 offs) by (unfold offs; simpl; tauto). assert (I5 : In o5 offs) by (unfold offs; simpl; tauto).
  assert (I6 : In o6 offs) by (unfold offs; simpl; tauto). assert (I7 : In o7 offs) by (unfold offs; simpl; tauto).
  pose proof (netW_net _ _ _ _ _ _ _ _ (Hw _ I0) (Hw _ I1) (Hw _ I2) (Hw _ I3) (Hw _ I4) (Hw _ I5) (Hw _ I6) (Hw _ I7)) as HN.
  rewrite HN in HA0, HA1, HA2, HA3, HA4, HA5, HA6, HA7.
  assert (ZL : forall i, (i < 8)%nat -> Zlength (nth i (net (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)) []) = 128)
    by (intros i Hi; apply Zlength_net_nth; try apply Hw; assumption).
  pose proof (pack_k8_net128 X kc o0 o1 o2 o3 o4 o5 o6 o7 C HC HC8 HCk Ho) as HP.
  pose proof (Zlength_pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7 ltac:(lia)) as HZP.
  assert (HK : 8 * C + 1024 <= 64 * kbc kc).
  { unfold kbc. pose proof (Z.div_mod (kc + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (kc + 7) 8 ltac:(lia)). lia. }
  assert (HR : Forall (fun v => 0 <= v < 256) (net_out' (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C))).
  { rewrite <- HP. apply Forall_sublist_byte; [ apply pack_k8_range; exact HX | lia | lia ]. }
  unfold net_out' in HR. rewrite !Forall_app in HR.
  destruct HR as (R0 & R2 & R4 & R6 & R1 & R3 & R5 & R7).
  subst d.
  pose proof (k128_merge pp x (8 * C) L A0 A1 A2 A3 A4 A5 A6 A7 ltac:(lia) ltac:(subst L; rewrite Zlength_sublist by lia; lia) Hx
    ltac:(rewrite HA0; apply ZL; lia) ltac:(rewrite HA1; apply ZL; lia) ltac:(rewrite HA2; apply ZL; lia) ltac:(rewrite HA3; apply ZL; lia)
    ltac:(rewrite HA4; apply ZL; lia) ltac:(rewrite HA5; apply ZL; lia) ltac:(rewrite HA6; apply ZL; lia) ltac:(rewrite HA7; apply ZL; lia)
    ltac:(rewrite HA0; exact R0) ltac:(rewrite HA1; exact R2) ltac:(rewrite HA2; exact R4) ltac:(rewrite HA3; exact R6)
    ltac:(rewrite HA4; exact R1) ltac:(rewrite HA5; exact R3) ltac:(rewrite HA6; exact R5) ltac:(rewrite HA7; exact R7)) as HM.
  sep_apply HM.
  assert (HS : sublist 0 (8 * C + 1024) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) = L ++ A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7).
  { rewrite (sublist_split 0 (8 * C + 1024) (8 * C)) by lia. rewrite HP. subst L.
    unfold net_out'. rewrite HA0, HA1, HA2, HA3, HA4, HA5, HA6, HA7. reflexivity. }
  rewrite HS. entailer!.
Qed.
