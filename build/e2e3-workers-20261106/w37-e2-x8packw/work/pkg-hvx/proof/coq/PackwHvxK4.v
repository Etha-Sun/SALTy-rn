(* HVX K helper, part 4: windows of the weight bytes and the layout of one 8x128 step. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma sublist_map_Z : forall (f : Z -> Z) (l : list Z) lo hi, sublist lo hi (map f l) = map f (sublist lo hi l).
Proof. intros. unfold sublist. rewrite firstn_map, skipn_map. reflexivity. Qed.

Lemma Forall_of_Znth : forall (l : list Z), (forall i, 0 <= i < Zlength l -> 0 <= Znth i l 0 < 256) -> Forall (fun v => 0 <= v < 256) l.
Proof.
  intros l H. rewrite Forall_forall. intros x Hx. destruct (In_nth l x 0 Hx) as [n [Hn E]].
  specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H. rewrite <- E. apply H. rewrite Zlength_correct. lia.
Qed.

Lemma bytes_sublist : forall X lo hi, bytes_ok X -> 0 <= lo <= hi -> hi <= Zlength X -> Forall (fun v => 0 <= v < 256) (sublist lo hi X).
Proof.
  intros X lo hi H Hl Hh. apply Forall_of_Znth. intros i Hi.
  rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia. apply bytes_znth. exact H.
Qed.

Lemma win_s8 : forall X idx, bytes_ok X -> 0 <= idx -> idx + 128 <= Zlength X ->
  hvx_load_s8 (hvx_store_s8 X) idx = sublist idx (idx + 128) X.
Proof.
  intros X idx H Hi Hl. unfold hvx_load_s8.
  unfold hvx_store_s8 at 1. rewrite sublist_map_Z.
  pose proof (map_s8_mod (sublist idx (idx + 128) X) (bytes_sublist X idx (idx + 128) H ltac:(lia) Hl)) as E.
  unfold hvx_store_s8 in E. exact E.
Qed.

Definition win (X : list Z) (o C : Z) : list Z := sublist (o + C) (o + C + 128) X.

Lemma Zlength_win : forall X o C, 0 <= o + C -> o + C + 128 <= Zlength X -> Zlength (win X o C) = 128.
Proof. intros. unfold win. rewrite Zlength_sublist by lia. lia. Qed.

Lemma pack_k8_net128 : forall X kc o0 o1 o2 o3 o4 o5 o6 o7 C,
  0 <= C -> C mod 8 = 0 -> C + 128 <= kc ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  sublist (8 * C) (8 * C + 1024) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) =
  net_out' (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C).
Proof.
  intros X kc o0 o1 o2 o3 o4 o5 o6 o7 C HC HC8 HCk Ho.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil).
  assert (Hw : forall oi, In oi offs -> Zlength (win X oi C) = 128).
  { intros oi Hin. destruct (Ho oi Hin). apply Zlength_win; lia. }
  assert (H0 : In o0 offs) by (unfold offs; simpl; tauto).
  assert (H1 : In o1 offs) by (unfold offs; simpl; tauto).
  assert (H2 : In o2 offs) by (unfold offs; simpl; tauto).
  assert (H3 : In o3 offs) by (unfold offs; simpl; tauto).
  assert (H4 : In o4 offs) by (unfold offs; simpl; tauto).
  assert (H5 : In o5 offs) by (unfold offs; simpl; tauto).
  assert (H6 : In o6 offs) by (unfold offs; simpl; tauto).
  assert (H7 : In o7 offs) by (unfold offs; simpl; tauto).
  rewrite (net_pack (fun r i => Znth (Znth r offs 0 + C + i) X 0) (win X o0 C) (win X o1 C) (win X o2 C) (win X o3 C) (win X o4 C) (win X o5 C) (win X o6 C) (win X o7 C)
    (Hw _ H0) (Hw _ H1) (Hw _ H2) (Hw _ H3) (Hw _ H4) (Hw _ H5) (Hw _ H6) (Hw _ H7)).
  2: { intros r i Hr Hi. unfold win.
       assert (Hc : forall oi, In oi offs -> 0 <= oi /\ oi + kc <= Zlength X) by exact Ho.
       assert (Hr' : r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
       assert (E : Znth 0 offs 0 = o0 /\ Znth 1 offs 0 = o1 /\ Znth 2 offs 0 = o2 /\ Znth 3 offs 0 = o3 /\ Znth 4 offs 0 = o4 /\ Znth 5 offs 0 = o5 /\ Znth 6 offs 0 = o6 /\ Znth 7 offs 0 = o7)
         by (repeat split; reflexivity).
       destruct E as (E0 & E1 & E2 & E3 & E4 & E5 & E6 & E7).
       destruct Hr' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; simpl;
       [ destruct (Ho o0 H0) | destruct (Ho o1 H1) | destruct (Ho o2 H2) | destruct (Ho o3 H3) | destruct (Ho o4 H4) | destruct (Ho o5 H5) | destruct (Ho o6 H6) | destruct (Ho o7 H7) ];
       rewrite Znth_sublist by lia; rewrite ?E0, ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7; f_equal; lia. }
  pose proof (Zlength_pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7 ltac:(lia)) as HP.
  assert (HK : 8 * C + 1024 <= 64 * kbc kc).
  { unfold kbc. pose proof (Z.div_mod (kc + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (kc + 7) 8 ltac:(lia)). lia. }
  apply list_ext_Znth.
  - rewrite Zlength_sublist by lia. rewrite Zlength_hgen by lia. lia.
  - intros i Hi. rewrite Zlength_sublist in Hi by lia.
    rewrite Znth_sublist by lia. rewrite Znth_hgen by lia.
    unfold pack_k8. rewrite Znth_zgen by lia. cbv zeta.
    pose proof (Z.div_mod C 8 ltac:(lia)) as Dc. rewrite HC8 in Dc.
    assert (Hq : (i + 8 * C) / 64 = i / 64 + C / 8).
    { replace (i + 8 * C) with (i + (C / 8) * 64) by lia. rewrite Z.div_add by lia. lia. }
    assert (Hm : (i + 8 * C) mod 64 = i mod 64).
    { replace (i + 8 * C) with (i + (C / 8) * 64) by lia. rewrite Z.mod_add by lia. lia. }
    assert (Hm8 : (i + 8 * C) mod 8 = i mod 8).
    { replace (i + 8 * C) with (i + (C * 1) * 8) by lia. rewrite Z.mod_add by lia. lia. }
    rewrite Hq, Hm, Hm8.
    pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
    assert (Hi64 : 0 <= i / 64 < 16) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    assert (Hb : (i / 64 + C / 8) * 8 + i mod 8 <? kc = true) by (apply Z.ltb_lt; lia).
    rewrite Hb.
    cbv beta. f_equal. unfold offs. lia.
Qed.

Lemma k128_merge : forall pp x d (L A0 A1 A2 A3 A4 A5 A6 A7 : list Z), 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  Zlength A0 = 128 -> Zlength A1 = 128 -> Zlength A2 = 128 -> Zlength A3 = 128 -> Zlength A4 = 128 -> Zlength A5 = 128 -> Zlength A6 = 128 -> Zlength A7 = 128 ->
  Forall (fun v => 0 <= v < 256) A0 -> Forall (fun v => 0 <= v < 256) A1 -> Forall (fun v => 0 <= v < 256) A2 -> Forall (fun v => 0 <= v < 256) A3 ->
  Forall (fun v => 0 <= v < 256) A4 -> Forall (fun v => 0 <= v < 256) A5 -> Forall (fun v => 0 <= v < 256) A6 -> Forall (fun v => 0 <= v < 256) A7 ->
  out_pfx pp d L **
  CharArray.full (x + 896 * 1) 128 (hvx_store_s8 A7) ** CharArray.full (x + 768 * 1) 128 (hvx_store_s8 A6) ** CharArray.full (x + 640 * 1) 128 (hvx_store_s8 A5) ** CharArray.full (x + 512 * 1) 128 (hvx_store_s8 A4) **
  CharArray.full (x + 384 * 1) 128 (hvx_store_s8 A3) ** CharArray.full (x + 256 * 1) 128 (hvx_store_s8 A2) ** CharArray.full (x + 128 * 1) 128 (hvx_store_s8 A1) ** CharArray.full (x + 0 * 1) 128 (hvx_store_s8 A0)
  |-- out_pfx pp (d + 1024) (L ++ A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7).
Proof.
  intros pp x d L A0 A1 A2 A3 A4 A5 A6 A7 Hd HL Hx H0 H1 H2 H3 H4 H5 H6 H7 F0 F1 F2 F3 F4 F5 F6 F7.
  unfold out_pfx.
  sep_apply (c_full_to_uc_s8 (x + 896 * 1) 128 A7 F7). sep_apply (c_full_to_uc_s8 (x + 768 * 1) 128 A6 F6).
  sep_apply (c_full_to_uc_s8 (x + 640 * 1) 128 A5 F5). sep_apply (c_full_to_uc_s8 (x + 512 * 1) 128 A4 F4).
  sep_apply (c_full_to_uc_s8 (x + 384 * 1) 128 A3 F3). sep_apply (c_full_to_uc_s8 (x + 256 * 1) 128 A2 F2).
  sep_apply (c_full_to_uc_s8 (x + 128 * 1) 128 A1 F1). sep_apply (c_full_to_uc_s8 (x + 0 * 1) 128 A0 F0).
  sep_apply (uc_merge (x + 768 * 1) (x + 896 * 1) 128 128 A6 A7 ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 640 * 1) (x + 768 * 1) 128 256 A5 (A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 512 * 1) (x + 640 * 1) 128 384 A4 (A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 384 * 1) (x + 512 * 1) 128 512 A3 (A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 256 * 1) (x + 384 * 1) 128 640 A2 (A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 128 * 1) (x + 256 * 1) 128 768 A1 (A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 0 * 1) (x + 128 * 1) 128 896 A0 (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp (x + 0 * 1) d 1024 L (A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  try rewrite <- !app_assoc.
  entailer!.
Qed.
