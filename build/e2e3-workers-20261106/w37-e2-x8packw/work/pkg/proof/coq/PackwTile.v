(* List facts about the K tile [pack_k8] used by the K helper and the kernel proofs. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel RvvArray.
From PackwRef Require Import PackwRef PackwK PackwLemmas.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma Zlength_pack_k8 : forall kc X o0 o1 o2 o3 o4 o5 o6 o7, 0 <= kc ->
  Zlength (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) = 64 * kbc kc.
Proof. intros. unfold pack_k8. apply zgen_length. unfold kbc. apply Z.mul_nonneg_nonneg; [lia|]. apply Z.div_pos; lia. Qed.

Lemma Znth_concat_8 : forall (L : list (list Z)), (forall l, In l L -> Zlength l = 8) ->
  forall i j, 0 <= i < Z.of_nat (length L) -> 0 <= j < 8 ->
  Znth (8 * i + j) (concat L) 0 = Znth j (nth (Z.to_nat i) L nil) 0.
Proof.
  induction L as [|a L IH]; intros HL i j Hi Hj.
  - simpl in Hi. lia.
  - simpl concat.
    assert (Ha : Zlength a = 8) by (apply HL; left; reflexivity).
    destruct (Z_lt_ge_dec i 1) as [H0 | H1].
    + assert (i = 0) by lia. subst i.
      rewrite app_Znth1 by lia. simpl. replace (8 * 0 + j) with j by lia. reflexivity.
    + rewrite app_Znth2 by lia. rewrite Ha.
      replace (8 * i + j - 8) with (8 * (i - 1) + j) by lia.
      rewrite IH by (try (intros; apply HL; right; assumption); simpl in Hi; lia).
      replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. reflexivity.
Qed.

Lemma concat_8 : forall (l0 l1 l2 l3 l4 l5 l6 l7 : list Z),
  concat (l0 :: l1 :: l2 :: l3 :: l4 :: l5 :: l6 :: l7 :: nil) = l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7.
Proof. intros. simpl concat. rewrite app_nil_r. reflexivity. Qed.

Lemma Znth_tail_row : forall (X : list Z) a r j,
  1 <= r <= 7 -> 0 <= a -> a + r <= Zlength X -> 0 <= j < 8 ->
  Znth j (tail_row r (sublist a (a + r) X)) 0 = if j <? r then Znth (j + a) X 0 else 0.
Proof.
  intros X a r j Hr Ha Hb Hj. unfold tail_row.
  destruct (Z_lt_ge_dec j r) as [H | H].
  - assert (E : (j <? r) = true) by (apply Z.ltb_lt; lia). rewrite E. rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist by lia. reflexivity.
  - assert (E : (j <? r) = false) by (apply Z.ltb_ge; lia). rewrite E.
    rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia. apply Znth_zeros. lia.
Qed.

Lemma nth_map_Znth : forall (F : Z -> list Z) (offs : list Z) i,
  0 <= i < Zlength offs -> nth (Z.to_nat i) (map F offs) nil = F (Znth i offs 0).
Proof.
  intros F offs i Hi. unfold Znth.
  assert (Hl : (Z.to_nat i < length offs)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia).
  rewrite (nth_indep _ nil (F 0) ) by (rewrite length_map; assumption).
  rewrite (map_nth F offs 0 (Z.to_nat i)). reflexivity.
Qed.

(* the 8 rows of the final (zero padded) K group appended to the finished prefix give the whole tile *)
Lemma pack_k8_tail : forall (X : list Z) kc kg r o0 o1 o2 o3 o4 o5 o6 o7,
  kc = 8 * kg + r -> 1 <= r <= 7 -> 0 <= kg ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7 =
  sublist 0 (64 * kg) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) ++
  (tail_row r (sublist (o0 + 8 * kg) (o0 + 8 * kg + r) X) ++ tail_row r (sublist (o1 + 8 * kg) (o1 + 8 * kg + r) X) ++
   tail_row r (sublist (o2 + 8 * kg) (o2 + 8 * kg + r) X) ++ tail_row r (sublist (o3 + 8 * kg) (o3 + 8 * kg + r) X) ++
   tail_row r (sublist (o4 + 8 * kg) (o4 + 8 * kg + r) X) ++ tail_row r (sublist (o5 + 8 * kg) (o5 + 8 * kg + r) X) ++
   tail_row r (sublist (o6 + 8 * kg) (o6 + 8 * kg + r) X) ++ tail_row r (sublist (o7 + 8 * kg) (o7 + 8 * kg + r) X)).
Proof.
  intros X kc kg r o0 o1 o2 o3 o4 o5 o6 o7 Hkc Hr Hkg Ho.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil).
  set (F := fun oi => tail_row r (sublist (oi + 8 * kg) (oi + 8 * kg + r) X)).
  assert (Hoffs : Zlength offs = 8) by reflexivity.
  assert (Hkbc : kbc kc = kg + 1) by (unfold kbc; rewrite Hkc; symmetry; apply Z.div_unique with (r := r - 1); lia).
  set (P := pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7).
  assert (HP : Zlength P = 64 * (kg + 1)) by (unfold P; rewrite Zlength_pack_k8 by lia; rewrite Hkbc; lia).
  assert (HF : forall oi, 0 <= oi /\ oi + kc <= Zlength X -> Zlength (F oi) = 8).
  { intros oi [A B]. unfold F, tail_row. rewrite Zlength_app, Zlength_sublist by lia. rewrite Zlength_zeros by lia. lia. }
  assert (Hlen : forall l, In l (map F offs) -> Zlength l = 8).
  { intros l Hl. apply in_map_iff in Hl. destruct Hl as [oi [<- Hin]]. apply HF. apply Ho. exact Hin. }
  assert (Hcat : concat (map F offs) = F o0 ++ F o1 ++ F o2 ++ F o3 ++ F o4 ++ F o5 ++ F o6 ++ F o7)
    by (unfold offs; simpl map; apply concat_8).
  change (tail_row r (sublist (o0 + 8 * kg) (o0 + 8 * kg + r) X) ++ tail_row r (sublist (o1 + 8 * kg) (o1 + 8 * kg + r) X) ++
   tail_row r (sublist (o2 + 8 * kg) (o2 + 8 * kg + r) X) ++ tail_row r (sublist (o3 + 8 * kg) (o3 + 8 * kg + r) X) ++
   tail_row r (sublist (o4 + 8 * kg) (o4 + 8 * kg + r) X) ++ tail_row r (sublist (o5 + 8 * kg) (o5 + 8 * kg + r) X) ++
   tail_row r (sublist (o6 + 8 * kg) (o6 + 8 * kg + r) X) ++ tail_row r (sublist (o7 + 8 * kg) (o7 + 8 * kg + r) X))
    with (F o0 ++ F o1 ++ F o2 ++ F o3 ++ F o4 ++ F o5 ++ F o6 ++ F o7).
  rewrite <- Hcat.
  assert (HC : Zlength (concat (map F offs)) = 64).
  { rewrite Hcat. rewrite !Zlength_app.
    rewrite (HF o0), (HF o1), (HF o2), (HF o3), (HF o4), (HF o5), (HF o6), (HF o7) by (apply Ho; simpl; tauto). lia. }
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_app, HP, HC, Zlength_sublist by lia.
  split; [ lia | ].
  intros p Hp.
  destruct (Z_lt_ge_dec p (64 * kg)) as [Hlt | Hge].
  - rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
    rewrite Znth_sublist0 by lia. reflexivity.
  - rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia.
    set (q := p - (64 * kg - 0)).
    assert (Hq : 0 <= q < 64) by (unfold q; lia).
    assert (Hq8 : q = 8 * (q / 8) + q mod 8) by (apply Z.div_mod; lia).
    assert (Hm := Z.mod_pos_bound q 8 ltac:(lia)).
    assert (Hd : 0 <= q / 8 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    rewrite Hq8 at 1.
    rewrite Znth_concat_8 by (try assumption; simpl; lia).
    rewrite nth_map_Znth by lia.
    unfold P, pack_k8. rewrite Znth_zgen by (rewrite Hkbc; lia).
    assert (Hpdiv : p / 64 = kg) by (symmetry; apply Z.div_unique with (r := q); unfold q; lia).
    assert (Hpmod : p mod 64 = q) by (symmetry; apply Z.mod_unique with (q := kg); unfold q; lia).
    rewrite Hpdiv, Hpmod.
    assert (Hrow : q / 8 = q / 8) by reflexivity.
    assert (Hj : p mod 8 = q mod 8).
    { assert (Hp8 : p = 8 * (kg * 8 + q / 8) + q mod 8) by (unfold q in *; lia).
      symmetry. apply Z.mod_unique with (q := kg * 8 + q / 8); lia. }
    rewrite Hj.
    unfold offs, F.
    assert (HoRow : 0 <= Znth (q / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 /\
                    Znth (q / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 + kc <= Zlength X).
    { apply Ho. unfold Znth. apply nth_In. simpl. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. simpl. lia. }
    rewrite Znth_tail_row by lia.
    assert (Hc : (kg * 8 + q mod 8 <? kc) = (q mod 8 <? r)).
    { destruct (Z_lt_ge_dec (q mod 8) r) as [A | A].
      - rewrite (proj2 (Z.ltb_lt (kg * 8 + q mod 8) kc)) by lia. rewrite (proj2 (Z.ltb_lt (q mod 8) r)) by lia. reflexivity.
      - rewrite (proj2 (Z.ltb_ge (kg * 8 + q mod 8) kc)) by lia. rewrite (proj2 (Z.ltb_ge (q mod 8) r)) by lia. reflexivity. }
    rewrite Hc.
    destruct (q mod 8 <? r); [ | reflexivity ].
    f_equal. lia.
Qed.

(* ---- arithmetic of the K-group counters ---- *)
Lemma kc_split : forall kc kg r, 0 <= kc -> r = Z.land kc 7 -> kg = Z.shiftr kc 3 ->
  kc = 8 * kg + r /\ 0 <= r < 8 /\ kg = kc / 8 /\ r = kc mod 8 /\ (kc + 7) / 8 = (if r =? 0 then kg else kg + 1).
Proof.
  intros kc kg r H0 Hr Hk.
  assert (E1 : Z.land kc 7 = kc mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (E2 : Z.shiftr kc 3 = kc / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite E1 in Hr. rewrite E2 in Hk.
  assert (Hm : 0 <= kc mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hd := Z.div_mod kc 8 ltac:(lia)).
  assert (Hc : kc = 8 * kg + r) by lia.
  repeat split; try lia.
  destruct (Z.eqb_spec r 0) as [E | E].
  - symmetry. apply Z.div_unique with (r := 7); lia.
  - symmetry. apply Z.div_unique with (r := r - 1); lia.
Qed.

Lemma kc_basic : forall kc kg r, 0 <= kc -> r = Z.land kc 7 -> kg = Z.shiftr kc 3 -> kc = 8 * kg + r /\ 0 <= r < 8.
Proof. intros. destruct (kc_split kc kg r H H0 H1) as [A [B _]]. split; assumption. Qed.

(* one loop step of the K helper: VL full K groups starting at group d are the join of the eight 8*VL byte row slices *)
Lemma Zlength_join8 : forall N V0 V1 V2 V3 V4 V5 V6 V7,
  length V0 = (8 * N)%nat -> length V1 = (8 * N)%nat -> length V2 = (8 * N)%nat -> length V3 = (8 * N)%nat ->
  length V4 = (8 * N)%nat -> length V5 = (8 * N)%nat -> length V6 = (8 * N)%nat -> length V7 = (8 * N)%nat ->
  length (rv_join8_zip N V0 V1 V2 V3 V4 V5 V6 V7) = (64 * N)%nat.
Proof.
  intros N V0 V1 V2 V3 V4 V5 V6 V7 L0 L1 L2 L3 L4 L5 L6 L7.
  assert (LZ01 : length (rv_zip_rows 8 8 N V0 V1) = (16 * N)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ23 : length (rv_zip_rows 8 8 N V2 V3) = (16 * N)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ45 : length (rv_zip_rows 8 8 N V4 V5) = (16 * N)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ67 : length (rv_zip_rows 8 8 N V6 V7) = (16 * N)%nat) by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ0123 : length (rv_zip_rows 16 16 N (rv_zip_rows 8 8 N V0 V1) (rv_zip_rows 8 8 N V2 V3)) = (32 * N)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  assert (LZ4567 : length (rv_zip_rows 16 16 N (rv_zip_rows 8 8 N V4 V5) (rv_zip_rows 8 8 N V6 V7)) = (32 * N)%nat)
    by (rewrite rv_zip_rows_length; simpl; lia).
  unfold rv_join8_zip. rewrite rv_zip_rows_length; simpl; lia.
Qed.

Lemma pack_k8_slice : forall (X : list Z) kc d vl o0 o1 o2 o3 o4 o5 o6 o7,
  0 <= d -> 0 <= vl -> 8 * (d + vl) <= kc ->
  (forall oi, In oi (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) -> 0 <= oi /\ oi + kc <= Zlength X) ->
  sublist (64 * d) (64 * (d + vl)) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) =
  rv_join8_zip (Z.to_nat vl)
    (sublist (o0 + 8 * d) (o0 + 8 * d + 8 * vl) X) (sublist (o1 + 8 * d) (o1 + 8 * d + 8 * vl) X)
    (sublist (o2 + 8 * d) (o2 + 8 * d + 8 * vl) X) (sublist (o3 + 8 * d) (o3 + 8 * d + 8 * vl) X)
    (sublist (o4 + 8 * d) (o4 + 8 * d + 8 * vl) X) (sublist (o5 + 8 * d) (o5 + 8 * d + 8 * vl) X)
    (sublist (o6 + 8 * d) (o6 + 8 * d + 8 * vl) X) (sublist (o7 + 8 * d) (o7 + 8 * d + 8 * vl) X).
Proof.
  intros X kc d vl o0 o1 o2 o3 o4 o5 o6 o7 Hd Hvl Hkc Ho.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil).
  set (F := fun oi => sublist (oi + 8 * d) (oi + 8 * d + 8 * vl) X).
  change (sublist (64 * d) (64 * (d + vl)) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) =
    rv_join8_zip (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7)).
  assert (HV : forall oi, In oi offs -> Zlength (F oi) = 8 * vl).
  { intros oi Hin. destruct (Ho oi Hin) as [A B]. unfold F. rewrite Zlength_sublist by lia. lia. }
  assert (HL : forall oi, In oi offs -> length (F oi) = (8 * Z.to_nat vl)%nat).
  { intros oi Hin. pose proof (HV oi Hin) as H. rewrite Zlength_correct in H. lia. }
  assert (Hin0 : In o0 offs) by (unfold offs; simpl; tauto).
  assert (Hin1 : In o1 offs) by (unfold offs; simpl; tauto).
  assert (Hin2 : In o2 offs) by (unfold offs; simpl; tauto).
  assert (Hin3 : In o3 offs) by (unfold offs; simpl; tauto).
  assert (Hin4 : In o4 offs) by (unfold offs; simpl; tauto).
  assert (Hin5 : In o5 offs) by (unfold offs; simpl; tauto).
  assert (Hin6 : In o6 offs) by (unfold offs; simpl; tauto).
  assert (Hin7 : In o7 offs) by (unfold offs; simpl; tauto).
  pose proof (Zlength_join8 (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7)
    (HL _ Hin0) (HL _ Hin1) (HL _ Hin2) (HL _ Hin3) (HL _ Hin4) (HL _ Hin5) (HL _ Hin6) (HL _ Hin7)) as LJ.
  set (J := rv_join8_zip (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7)) in *.
  assert (ZJ : Zlength J = 64 * vl) by (rewrite Zlength_correct, LJ; lia).
  assert (Hkb : d + vl <= kbc kc) by (unfold kbc; apply Z.div_le_lower_bound; lia).
  set (P := pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7).
  assert (HP : Zlength P = 64 * kbc kc) by (unfold P; apply Zlength_pack_k8; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by lia. rewrite ZJ.
  split; [ lia | ].
  intros p Hp.
  rewrite Znth_sublist by lia.
  assert (Hq := Z.div_mod p 64 ltac:(lia)).
  assert (Hr := Z.mod_pos_bound p 64 ltac:(lia)).
  set (i := p / 64) in *. set (q := p mod 64) in *.
  assert (Hq8 := Z.div_mod q 8 ltac:(lia)).
  assert (Hr8 := Z.mod_pos_bound q 8 ltac:(lia)).
  assert (Hk := Z.div_pos q 8).
  assert (Hk0 : 0 <= q / 8 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (Hp' : p + 64 * d = 64 * (d + i) + (8 * (q / 8) + q mod 8)) by lia.
  unfold P, pack_k8. rewrite Znth_zgen by lia.
  replace (p + 64 * d) with (64 * (d + i) + (8 * (q / 8) + q mod 8)) by lia.
  assert (HD : (64 * (d + i) + (8 * (q / 8) + q mod 8)) / 64 = d + i).
  { symmetry. apply Z.div_unique with (r := 8 * (q / 8) + q mod 8); lia. }
  assert (HM : (64 * (d + i) + (8 * (q / 8) + q mod 8)) mod 64 = 8 * (q / 8) + q mod 8).
  { symmetry. apply Z.mod_unique with (q := d + i); lia. }
  rewrite HD, HM.
  assert (HM8 : (8 * (q / 8) + q mod 8) / 8 = q / 8).
  { symmetry. apply Z.div_unique with (r := q mod 8); lia. }
  assert (HMM : (64 * (d + i) + (8 * (q / 8) + q mod 8)) mod 8 = q mod 8).
  { symmetry. apply Z.mod_unique with (q := 8 * (d + i) + q / 8); lia. }
  rewrite HM8, HMM.
  assert (Hlt : (d + i) * 8 + q mod 8 <? kc = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt.
  unfold J.
  assert (HJ : Znth p (rv_join8_zip (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7)) 0 =
               nth (Z.to_nat (64 * i + (8 * (q / 8) + q mod 8))) (rv_join8_zip (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7)) 0)
    by (unfold Znth; replace (64 * i + (8 * (q / 8) + q mod 8)) with p by lia; reflexivity).
  rewrite HJ.
  assert (Hiv : 0 <= i < Z.of_nat (Z.to_nat vl)) by (rewrite Z2Nat.id by lia; lia).
  rewrite (rv_join8_zip_nth (Z.to_nat vl) (F o0) (F o1) (F o2) (F o3) (F o4) (F o5) (F o6) (F o7) i (q / 8) (q mod 8)
    (HL _ Hin0) (HL _ Hin1) (HL _ Hin2) (HL _ Hin3) (HL _ Hin4) (HL _ Hin5) (HL _ Hin6) (HL _ Hin7)
    Hiv Hk0 ltac:(lia)).
  assert (Hmap : nth (Z.to_nat (q / 8)) (F o0 :: F o1 :: F o2 :: F o3 :: F o4 :: F o5 :: F o6 :: F o7 :: nil) nil
               = F (Znth (q / 8) offs 0)).
  { change (F o0 :: F o1 :: F o2 :: F o3 :: F o4 :: F o5 :: F o6 :: F o7 :: nil) with (map F offs).
    apply nth_map_Znth. assert (Hoffs : Zlength offs = 8) by reflexivity. rewrite Hoffs. lia. }
  rewrite Hmap.
  assert (HIn : In (Znth (q / 8) offs 0) offs).
  { unfold Znth. apply nth_In. unfold offs. simpl. lia. }
  destruct (Ho _ HIn) as [A B].
  change (nth (Z.to_nat (8 * i + q mod 8)) (F (Znth (q / 8) offs 0)) 0) with (Znth (8 * i + q mod 8) (F (Znth (q / 8) offs 0)) 0).
  unfold F. rewrite Znth_sublist by lia.
  fold offs.
  f_equal. lia.
Qed.

(* ---- merging byte arrays ---- *)
Section MergeSec.
Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope sets.

Lemma uc_merge : forall x y n k (l1 l2 : list Z), 0 <= n -> 0 <= k -> y = x + n ->
  UCharArray.full x n l1 ** UCharArray.full y k l2 |-- UCharArray.full x (n + k) (l1 ++ l2).
Proof.
  intros. subst y.
  pose proof (UCharArray.full_merge_to_full x n (n + k) l1 l2 ltac:(lia)) as Hm.
  rewrite sizeof_uchar in Hm. replace (n * 1) with n in Hm by lia. replace (n + k - n) with k in Hm by lia.
  exact Hm.
Qed.

(* [rv_sliced_join8] with the atoms in the order QCP produces them (column 7 first, flat separating conjunction) *)
Lemma join8_vc : forall b vl V0 V1 V2 V3 V4 V5 V6 V7, 0 <= vl ->
  Zlength V0 = 8 * vl -> Zlength V1 = 8 * vl -> Zlength V2 = 8 * vl -> Zlength V3 = 8 * vl ->
  Zlength V4 = 8 * vl -> Zlength V5 = 8 * vl -> Zlength V6 = 8 * vl -> Zlength V7 = 8 * vl ->
  rv_sliced_full (b + 56) 64 vl 8 V7 ** rv_sliced_full (b + 48) 64 vl 8 V6 ** rv_sliced_full (b + 40) 64 vl 8 V5 **
  rv_sliced_full (b + 32) 64 vl 8 V4 ** rv_sliced_full (b + 24) 64 vl 8 V3 ** rv_sliced_full (b + 16) 64 vl 8 V2 **
  rv_sliced_full (b + 8) 64 vl 8 V1 ** rv_sliced_full b 64 vl 8 V0 |--
  UCharArray.full b (64 * vl) (rv_join8_zip (Z.to_nat vl) V0 V1 V2 V3 V4 V5 V6 V7).
Proof.
  intros.
  pose proof (rv_sliced_join8 b vl V0 V1 V2 V3 V4 V5 V6 V7 H H0 H1 H2 H3 H4 H5 H6 H7) as Hj.
  eapply derivable1_trans; [ | exact Hj ].
  entailer!.
Qed.

Lemma uc_merge_m : forall x y n k m (l1 l2 : list Z), 0 <= n -> 0 <= k -> y = x + n -> m = n + k ->
  UCharArray.full x n l1 ** UCharArray.full y k l2 |-- UCharArray.full x m (l1 ++ l2).
Proof. intros. subst m. apply uc_merge; assumption. Qed.

(* the 8 tail rows and the finished prefix form the whole K tile *)
Lemma merge_tail8 : forall out_pre o kg (P0 T0 T1 T2 T3 T4 T5 T6 T7 : list Z),
  0 <= kg -> o = out_pre + 64 * kg * 1 ->
  out_pfx out_pre (64 * kg) P0 **
  tail_out (o + 56 * 1) 8 T7 ** tail_out (o + 48 * 1) 8 T6 ** tail_out (o + 40 * 1) 8 T5 ** tail_out (o + 32 * 1) 8 T4 **
  tail_out (o + 24 * 1) 8 T3 ** tail_out (o + 16 * 1) 8 T2 ** tail_out (o + 8 * 1) 8 T1 ** tail_out (o + 0 * 1) 8 T0
  |-- kout out_pre (64 * kg + 64) (P0 ++ (T0 ++ T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7)).
Proof.
  intros. unfold out_pfx, tail_out, kout.
  sep_apply (uc_merge (o + 48 * 1) (o + 56 * 1) 8 8 T6 T7 ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 40 * 1) (o + 48 * 1) 8 16 T5 (T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 32 * 1) (o + 40 * 1) 8 24 T4 (T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 24 * 1) (o + 32 * 1) 8 32 T3 (T4 ++ T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 16 * 1) (o + 24 * 1) 8 40 T2 (T3 ++ T4 ++ T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 8 * 1) (o + 16 * 1) 8 48 T1 (T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge (o + 0 * 1) (o + 8 * 1) 8 56 T0 (T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge out_pre (o + 0 * 1) (64 * kg) 64 P0 (T0 ++ T1 ++ T2 ++ T3 ++ T4 ++ T5 ++ T6 ++ T7) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.
Lemma uu_split : forall x y n k m, 0 <= n -> 0 <= k -> y = x + n -> m = n + k ->
  UCharArray.undef_full x m |-- UCharArray.undef_full x n ** UCharArray.undef_full y k.
Proof.
  intros. subst y m.
  pose proof (UCharArray.undef_full_split_to_undef_full x n (n + k) ltac:(lia)) as Hm.
  rewrite sizeof_uchar in Hm. replace (n * 1) with n in Hm by lia. replace (n + k - n) with k in Hm by lia.
  exact Hm.
Qed.

Lemma uu_merge : forall x y n k, 0 <= n -> 0 <= k -> y = x + n ->
  UCharArray.undef_full x n ** UCharArray.undef_full y k |-- UCharArray.undef_full x (n + k).
Proof.
  intros. subst y.
  pose proof (UCharArray.undef_full_merge_to_undef_full x n (n + k) ltac:(lia)) as Hm.
  rewrite sizeof_uchar in Hm. replace (n * 1) with n in Hm by lia. replace (n + k - n) with k in Hm by lia.
  exact Hm.
Qed.

(* a 64 byte block into its 8 rows of 8 bytes *)
Lemma undef_split8 : forall x,
  UCharArray.undef_full x 64 |--
  UCharArray.undef_full (x + 0 * 1) 8 ** UCharArray.undef_full (x + 8 * 1) 8 ** UCharArray.undef_full (x + 16 * 1) 8 **
  UCharArray.undef_full (x + 24 * 1) 8 ** UCharArray.undef_full (x + 32 * 1) 8 ** UCharArray.undef_full (x + 40 * 1) 8 **
  UCharArray.undef_full (x + 48 * 1) 8 ** UCharArray.undef_full (x + 56 * 1) 8.
Proof.
  intros.
  replace (x + 0 * 1) with x by lia.
  sep_apply (uu_split x (x + 8 * 1) 8 56 64 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 8 * 1) (x + 16 * 1) 8 48 56 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 16 * 1) (x + 24 * 1) 8 40 48 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 24 * 1) (x + 32 * 1) 8 32 40 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 32 * 1) (x + 40 * 1) 8 24 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 40 * 1) (x + 48 * 1) 8 16 24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uu_split (x + 48 * 1) (x + 56 * 1) 8 8 16 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma sliced_undef_S : forall p s w k, rv_sliced_undef_nat p s w (S k) = UCharArray.undef_full p w ** rv_sliced_undef_nat (p + s) s w k.
Proof. intros. reflexivity. Qed.

(* VL consecutive 64 byte rows split into the 8 sliced columns of the K tile *)
Lemma sliced_undef8_nat : forall n x,
  UCharArray.undef_full x (64 * Z.of_nat n) |--
  rv_sliced_undef_nat x 64 8 n ** rv_sliced_undef_nat (x + 8) 64 8 n ** rv_sliced_undef_nat (x + 16) 64 8 n **
  rv_sliced_undef_nat (x + 24) 64 8 n ** rv_sliced_undef_nat (x + 32) 64 8 n ** rv_sliced_undef_nat (x + 40) 64 8 n **
  rv_sliced_undef_nat (x + 48) 64 8 n ** rv_sliced_undef_nat (x + 56) 64 8 n.
Proof.
  induction n; intros x.
  - replace (64 * Z.of_nat 0) with 0 by (simpl; lia).
    sep_apply (proj1 (UCharArray.undef_full_empty x)).
    simpl rv_sliced_undef_nat. entailer!.
  - replace (64 * Z.of_nat (S n)) with (64 + 64 * Z.of_nat n) by lia.
    sep_apply (uu_split x (x + 64) 64 (64 * Z.of_nat n) (64 + 64 * Z.of_nat n) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    sep_apply (undef_split8 x).
    pose proof (IHn (x + 64)) as IH.
    replace (x + 64 + 8) with (x + 8 + 64) in IH by lia.
    replace (x + 64 + 16) with (x + 16 + 64) in IH by lia.
    replace (x + 64 + 24) with (x + 24 + 64) in IH by lia.
    replace (x + 64 + 32) with (x + 32 + 64) in IH by lia.
    replace (x + 64 + 40) with (x + 40 + 64) in IH by lia.
    replace (x + 64 + 48) with (x + 48 + 64) in IH by lia.
    replace (x + 64 + 56) with (x + 56 + 64) in IH by lia.
    sep_apply IH.
    rewrite !sliced_undef_S.
    replace (x + 0 * 1) with x by lia.
    replace (x + 8 * 1) with (x + 8) by lia.
    replace (x + 16 * 1) with (x + 16) by lia.
    replace (x + 24 * 1) with (x + 24) by lia.
    replace (x + 32 * 1) with (x + 32) by lia.
    replace (x + 40 * 1) with (x + 40) by lia.
    replace (x + 48 * 1) with (x + 48) by lia.
    replace (x + 56 * 1) with (x + 56) by lia.
    entailer!.
Qed.

Lemma sliced_undef8 : forall vl x, 0 <= vl ->
  UCharArray.undef_full x (64 * vl) |--
  rv_sliced_undef x 64 vl 8 ** rv_sliced_undef (x + 8) 64 vl 8 ** rv_sliced_undef (x + 16) 64 vl 8 **
  rv_sliced_undef (x + 24) 64 vl 8 ** rv_sliced_undef (x + 32) 64 vl 8 ** rv_sliced_undef (x + 40) 64 vl 8 **
  rv_sliced_undef (x + 48) 64 vl 8 ** rv_sliced_undef (x + 56) 64 vl 8.
Proof.
  intros. unfold rv_sliced_undef.
  assert (E : vl = Z.of_nat (Z.to_nat vl)) by (rewrite Z2Nat.id by lia; lia).
  set (n := Z.to_nat vl) in *.
  rewrite E at 1. apply sliced_undef8_nat.
Qed.

End MergeSec.
