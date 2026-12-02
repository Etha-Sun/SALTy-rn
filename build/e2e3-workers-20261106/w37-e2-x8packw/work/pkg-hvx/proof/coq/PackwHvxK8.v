(* HVX K helper, part 8: the 8x8 step (eight 8-byte rows) as a single separation-logic lemma. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From VektoRvv Require Import RvvModel RvvArray.
From HvxLib Require Import HvxModel HvxMem HvxExt PackwHvxNet.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2 PackwHvxK3 PackwHvxK4 PackwHvxK5 PackwHvxK7.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma zip_one : forall w1 w2 (V1 V2 : list Z), 0 <= w1 -> 0 <= w2 -> Zlength V1 = w1 -> Zlength V2 = w2 -> rv_zip_rows w1 w2 1 V1 V2 = V1 ++ V2.
Proof.
  intros w1 w2 V1 V2 H1 H2 L1 L2. simpl rv_zip_rows.
  rewrite firstn_all2 by (rewrite Zlength_correct in L1; lia).
  rewrite firstn_all2 by (rewrite Zlength_correct in L2; lia).
  rewrite app_nil_r. reflexivity.
Qed.

Lemma join8_one : forall (V0 V1 V2 V3 V4 V5 V6 V7 : list Z),
  Zlength V0 = 8 -> Zlength V1 = 8 -> Zlength V2 = 8 -> Zlength V3 = 8 -> Zlength V4 = 8 -> Zlength V5 = 8 -> Zlength V6 = 8 -> Zlength V7 = 8 ->
  rv_join8_zip 1 V0 V1 V2 V3 V4 V5 V6 V7 = V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5 ++ V6 ++ V7.
Proof.
  intros V0 V1 V2 V3 V4 V5 V6 V7 H0 H1 H2 H3 H4 H5 H6 H7. unfold rv_join8_zip.
  rewrite (zip_one 8 8 V0 V1) by lia. rewrite (zip_one 8 8 V2 V3) by lia.
  rewrite (zip_one 8 8 V4 V5) by lia. rewrite (zip_one 8 8 V6 V7) by lia.
  rewrite (zip_one 16 16 (V0 ++ V1) (V2 ++ V3)) by (try rewrite Zlength_app; lia).
  rewrite (zip_one 16 16 (V4 ++ V5) (V6 ++ V7)) by (try rewrite Zlength_app; lia).
  rewrite (zip_one 32 32 ((V0 ++ V1) ++ V2 ++ V3) ((V4 ++ V5) ++ V6 ++ V7)) by (try rewrite !Zlength_app; lia).
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma k8_merge : forall pp x d (L A0 A1 A2 A3 A4 A5 A6 A7 : list Z), 0 <= d -> Zlength L = d -> x = pp + d * 1 ->
  Zlength A0 = 8 -> Zlength A1 = 8 -> Zlength A2 = 8 -> Zlength A3 = 8 -> Zlength A4 = 8 -> Zlength A5 = 8 -> Zlength A6 = 8 -> Zlength A7 = 8 ->
  out_pfx pp d L **
  UCharArray.full (x + 56 * 1) 8 A7 ** UCharArray.full (x + 48 * 1) 8 A6 ** UCharArray.full (x + 40 * 1) 8 A5 ** UCharArray.full (x + 32 * 1) 8 A4 **
  UCharArray.full (x + 24 * 1) 8 A3 ** UCharArray.full (x + 16 * 1) 8 A2 ** UCharArray.full (x + 8 * 1) 8 A1 ** UCharArray.full (x + 0 * 1) 8 A0
  |-- out_pfx pp (d + 64) (L ++ A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7).
Proof.
  intros pp x d L A0 A1 A2 A3 A4 A5 A6 A7 Hd HL Hx H0 H1 H2 H3 H4 H5 H6 H7.
  unfold out_pfx.
  sep_apply (uc_merge (x + 48 * 1) (x + 56 * 1) 8 8 A6 A7 ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 40 * 1) (x + 48 * 1) 8 16 A5 (A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 32 * 1) (x + 40 * 1) 8 24 A4 (A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 24 * 1) (x + 32 * 1) 8 32 A3 (A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 16 * 1) (x + 24 * 1) 8 40 A2 (A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 8 * 1) (x + 16 * 1) 8 48 A1 (A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (x + 0 * 1) (x + 8 * 1) 8 56 A0 (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge pp (x + 0 * 1) d 64 L (A0 ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ltac:(lia) ltac:(lia) ltac:(lia)).
  try rewrite <- !app_assoc.
  entailer!.
Qed.

Lemma k8_step : forall X kc o0 o1 o2 o3 o4 o5 o6 o7 C pp x d L,
  0 <= C -> C mod 8 = 0 -> C + 8 <= kc ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  d = 8 * C -> x = pp + d * 1 -> L = sublist 0 d (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) ->
  out_pfx pp d L **
  UCharArray.full (x + 56 * 1) 8 (sublist (o7 + C) (o7 + C + 8) X) ** UCharArray.full (x + 48 * 1) 8 (sublist (o6 + C) (o6 + C + 8) X) **
  UCharArray.full (x + 40 * 1) 8 (sublist (o5 + C) (o5 + C + 8) X) ** UCharArray.full (x + 32 * 1) 8 (sublist (o4 + C) (o4 + C + 8) X) **
  UCharArray.full (x + 24 * 1) 8 (sublist (o3 + C) (o3 + C + 8) X) ** UCharArray.full (x + 16 * 1) 8 (sublist (o2 + C) (o2 + C + 8) X) **
  UCharArray.full (x + 8 * 1) 8 (sublist (o1 + C) (o1 + C + 8) X) ** UCharArray.full (x + 0 * 1) 8 (sublist (o0 + C) (o0 + C + 8) X)
  |-- out_pfx pp (d + 64) (sublist 0 (d + 64) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7)).
Proof.
  intros X kc o0 o1 o2 o3 o4 o5 o6 o7 C pp x d L HC HC8 HCk Ho Hd Hx HL.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) in *.
  assert (Hs : forall oi, In oi offs -> Zlength (sublist (oi + C) (oi + C + 8) X) = 8).
  { intros oi Hin. destruct (Ho oi Hin). rewrite Zlength_sublist by lia. lia. }
  assert (I0 : In o0 offs) by (unfold offs; simpl; tauto). assert (I1 : In o1 offs) by (unfold offs; simpl; tauto).
  assert (I2 : In o2 offs) by (unfold offs; simpl; tauto). assert (I3 : In o3 offs) by (unfold offs; simpl; tauto).
  assert (I4 : In o4 offs) by (unfold offs; simpl; tauto). assert (I5 : In o5 offs) by (unfold offs; simpl; tauto).
  assert (I6 : In o6 offs) by (unfold offs; simpl; tauto). assert (I7 : In o7 offs) by (unfold offs; simpl; tauto).
  pose proof (Zlength_pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7 ltac:(lia)) as HZP.
  assert (HK : 8 * C + 64 <= 64 * kbc kc).
  { unfold kbc. pose proof (Z.div_mod (kc + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (kc + 7) 8 ltac:(lia)). lia. }
  assert (Ce : 8 * (C / 8) = C) by (pose proof (Z.div_mod C 8 ltac:(lia)); lia).
  assert (Cp : 0 <= C / 8) by (apply Z.div_pos; lia).
  pose proof (pack_k8_slice X kc (C / 8) 1 o0 o1 o2 o3 o4 o5 o6 o7 Cp ltac:(lia) ltac:(lia) Ho) as HSl.
  rewrite (Z.mul_comm 64 (C / 8)) in HSl. replace (64 * (C / 8 + 1)) with (8 * C + 64) in HSl by lia.
  replace (C / 8 * 64) with (8 * C) in HSl by lia.
  replace (8 * 1) with 8 in HSl by lia.
  replace (Z.to_nat 1) with 1%nat in HSl by reflexivity.
  rewrite Ce in HSl.
  rewrite (join8_one _ _ _ _ _ _ _ _ (Hs _ I0) (Hs _ I1) (Hs _ I2) (Hs _ I3) (Hs _ I4) (Hs _ I5) (Hs _ I6) (Hs _ I7)) in HSl.
  subst d.
  sep_apply (k8_merge pp x (8 * C) L _ _ _ _ _ _ _ _ ltac:(lia) ltac:(subst L; rewrite Zlength_sublist by lia; lia) Hx
    (Hs _ I0) (Hs _ I1) (Hs _ I2) (Hs _ I3) (Hs _ I4) (Hs _ I5) (Hs _ I6) (Hs _ I7)).
  rewrite (sublist_split 0 (8 * C + 64) (8 * C)) by lia. rewrite HSl. subst L.
  entailer!.
Qed.
