(* Facts about the whole-kernel loop structure of the x8c8 packer: bounds, block offsets, the block-step list identity. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel RvvArray.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile.
Local Open Scope Z_scope.
Local Open Scope list.

(* the K tile of one 8-row block fits in the address space: 64 * ceil(kc/8) < 2^64 (so the K helper's requirement holds) *)
Lemma kbc_lt : forall X Bl O0 wb ob bb hb g nc kc extra NT bias,
  bnd_ok X Bl O0 wb ob bb hb g nc kc extra NT bias -> 1 <= g -> nc <> 0 -> kc <> 0 -> 0 <= extra ->
  0 <= nc ->
  0 <= kc /\ 64 * ((kc + 7) / 8) < 65536 * 65536 * 65536 * 65536.
Proof.
  intros X Bl O0 wb ob bb hb g nc kc extra NT bias Hb Hg Hnc Hkc Hex Hnc0.
  unfold bnd_ok in Hb. destruct Hb as (Hwb & Hob & Hbb & Hg00 & Hnc00 & Hkc00 & Hex00 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT).
  assert (Hnc1 : 1 <= nc) by lia.
  pose proof (Zlength_nonneg X) as HXn.
  assert (Hgn0 : 1 <= g * nc) by nia.
  assert (Hkc0 : 0 <= kc) by nia.
  set (NB := (nc + 7) / 8) in *. set (BLK := 32 + 64 * ((kc + 7) / 8) + extra) in *.
  assert (HNB1 : 1 <= NB) by (subst NB; apply Z.div_le_lower_bound; lia).
  assert (Hgn : 1 <= g * NB) by nia.
  assert (HB1 : 32 + 64 * ((kc + 7) / 8) <= BLK) by (subst BLK; lia).
  assert (Hk0 : 0 <= (kc + 7) / 8) by (apply Z.div_pos; lia).
  assert (Hge : BLK <= g * NB * BLK) by nia.
  assert (Hlt : 2 ^ 64 = 65536 * 65536 * 65536 * 65536) by reflexivity.
  rewrite <- Hlt. split; lia.
Qed.

Ltac kbound :=
  match goal with
  | Hb : bnd_ok ?X ?Bl ?O0 ?wb ?ob ?bb ?hb ?g ?nc ?kc ?ex ?NT ?bias |- _ =>
      pose proof (kbc_lt X Bl O0 wb ob bb hb g nc kc ex NT bias Hb ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hkb;
      destruct Hkb
  end.

(* ---- the block step: finished prefix + header + K tile + untouched rest = finished prefix of the next block ---- *)
Section Merge.
Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope sets.

Lemma gap_eq : forall (REF O0 : list Z) a b, a <= b -> b <= Zlength REF -> b <= Zlength O0 -> 0 <= a ->
  (forall p, a <= p < b -> Znth p REF 0 = Znth p O0 0) -> sublist a b REF = sublist a b O0.
Proof.
  intros REF O0 a b Hab Hr Ho Ha H.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite !Zlength_sublist by lia. split; [ lia | ].
  intros i Hi. rewrite !Znth_sublist by lia. apply H. lia.
Qed.

Lemma block_list : forall (REF O0 : list Z) D PAYv BLKv NT,
  0 <= D -> 32 <= PAYv -> PAYv <= BLKv -> D + PAYv <= NT -> Zlength REF = NT -> Zlength O0 = NT ->
  (forall p, D + PAYv <= p < Z.min (D + BLKv) NT -> Znth p REF 0 = Znth p O0 0) ->
  sublist 0 D REF ++ sublist D (D + 32) REF ++ sublist (D + 32) (D + PAYv) REF ++ sublist (D + PAYv) NT O0 =
  pbuf REF O0 (Z.min (D + BLKv) NT).
Proof.
  intros REF O0 D PAYv BLKv NT H0 Hp Hb Hn HR HO Hg.
  unfold pbuf. rewrite HO.
  assert (Hm : D + PAYv <= Z.min (D + BLKv) NT) by lia.
  assert (Hm2 : Z.min (D + BLKv) NT <= NT) by lia.
  rewrite (sublist_split 0 (Z.min (D + BLKv) NT) (D + PAYv) REF) by lia.
  rewrite (sublist_split 0 (D + PAYv) (D + 32) REF) by lia.
  rewrite (sublist_split 0 (D + 32) D REF) by lia.
  rewrite (sublist_split (D + PAYv) NT (Z.min (D + BLKv) NT) O0) by lia.
  rewrite (gap_eq REF O0 (D + PAYv) (Z.min (D + BLKv) NT)) by (try assumption; lia).
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma block_merge : forall ob (REF O0 H K : list Z) D PAYv BLKv NT,
  0 <= D -> 32 <= PAYv -> PAYv <= BLKv -> D + PAYv <= NT -> Zlength REF = NT -> Zlength O0 = NT ->
  H = sublist D (D + 32) REF -> K = sublist (D + 32) (D + PAYv) REF ->
  (forall p, D + PAYv <= p < Z.min (D + BLKv) NT -> Znth p REF 0 = Znth p O0 0) ->
  out_done ob D (sublist 0 D REF) ** hdr_done (ob + D) 32 H ** kout (ob + D + 32) (PAYv - 32) K **
  out_rest (ob + D + PAYv) (NT - D - PAYv) (sublist (D + PAYv) NT O0)
  |-- out_buf ob NT (pbuf REF O0 (Z.min (D + BLKv) NT)).
Proof.
  intros ob REF O0 H K D PAYv BLKv NT H0 Hp Hb Hn HR HO HH HK Hg.
  rewrite <- (block_list REF O0 D PAYv BLKv NT) by assumption.
  unfold out_done, hdr_done, kout, out_rest, out_buf.
  subst H K.
  assert (L0 : Zlength (sublist 0 D REF) = D) by (rewrite Zlength_sublist by lia; lia).
  sep_apply (uc_merge_m ob (ob + D) D 32 (D + 32) (sublist 0 D REF) (sublist D (D + 32) REF) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge_m ob (ob + D + 32) (D + 32) (PAYv - 32) (D + PAYv) (sublist 0 D REF ++ sublist D (D + 32) REF) (sublist (D + 32) (D + PAYv) REF) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (uc_merge_m ob (ob + D + PAYv) (D + PAYv) (NT - D - PAYv) NT ((sublist 0 D REF ++ sublist D (D + 32) REF) ++ sublist (D + 32) (D + PAYv) REF) (sublist (D + PAYv) NT O0) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite <- !app_assoc.
  entailer!.
Qed.

(* [block_merge] with the atoms in the order QCP produces them for the main block (kout, out_done, hdr_done, out_rest) *)
Lemma block_merge_vc : forall ob (REF O0 H K : list Z) D PAYv BLKv NT,
  0 <= D -> 32 <= PAYv -> PAYv <= BLKv -> D + PAYv <= NT -> Zlength REF = NT -> Zlength O0 = NT ->
  H = sublist D (D + 32) REF -> K = sublist (D + 32) (D + PAYv) REF ->
  (forall p, D + PAYv <= p < Z.min (D + BLKv) NT -> Znth p REF 0 = Znth p O0 0) ->
  kout (ob + D + 32) (PAYv - 32) K ** out_done ob D (sublist 0 D REF) ** hdr_done (ob + D) 32 H **
  out_rest (ob + D + PAYv) (NT - D - PAYv) (sublist (D + PAYv) NT O0)
  |-- out_buf ob NT (pbuf REF O0 (Z.min (D + BLKv) NT)).
Proof.
  intros ob REF O0 H K D PAYv BLKv NT H0 Hp Hb Hn HR HO HH HK Hg.
  pose proof (block_merge ob REF O0 H K D PAYv BLKv NT H0 Hp Hb Hn HR HO HH HK Hg) as Hm.
  eapply derivable1_trans; [ | exact Hm ].
  entailer!.
Qed.

Lemma prop_only : forall (p : Prop) (R : Assertion), p -> R |-- “ p ”.
Proof. intros p R H. entailer!. Qed.

End Merge.

Import Snaive_C_Rules64.
Local Open Scope sac.
Local Open Scope sets.
(* split an entailment into its spatial part and its (left nested) pure conjuncts *)
Ltac split_pure :=
  apply split_pure_and_spatial_goals; [ | repeat (first [ match goal with |- _ |-- “ _ ” => apply prop_only end | apply derivable1s_truep_intros ]) ].

(* bias window of the copy_bias call: [k] words starting at word (gg * nc + (nc - n)) of the bias array *)
Lemma bwin_from : forall bb (Bl : list Z) hb b g_pre g nc_pre n k,
  hb = 1 -> 1 <= g -> g <= g_pre -> 0 <= n -> n <= nc_pre -> 0 <= k <= n -> 0 <= nc_pre ->
  Zlength Bl = hb * g_pre * nc_pre -> b = bb + 4 * (hb * ((g_pre - g) * nc_pre + (nc_pre - n) + 0)) ->
  bwin_ok bb (Zlength Bl) b k.
Proof.
  intros bb Bl hb b g_pre g nc_pre n k Hhb Hg1 Hg2 Hn1 Hn2 Hk Hnc HBl Hb. subst hb.
  unfold bwin_ok. rewrite HBl, Hb.
  assert (E : (g_pre - g + 1) * nc_pre <= g_pre * nc_pre) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E2 : 0 <= (g_pre - g) * nc_pre) by (apply Z.mul_nonneg_nonneg; lia).
  replace (bb + 4 * (1 * ((g_pre - g) * nc_pre + (nc_pre - n) + 0)) - bb) with (4 * ((g_pre - g) * nc_pre + (nc_pre - n))) by ring.
  split; [ lia | ]. split.
  - rewrite Z.mul_comm. apply Z.mod_mul. lia.
  - rewrite Z.mul_comm, Z.div_mul by lia. nia.
Qed.

Lemma sub_sub : forall (L : list Z) D a b, 0 <= D -> 0 <= a <= b -> D + b <= Zlength L ->
  sublist a b (sublist D (D + b) L) = sublist (D + a) (D + b) L.
Proof.
  intros L D a b HD Hab HL.
  assert (HI : Zlength (sublist D (D + b) L) = b) by (rewrite Zlength_sublist by lia; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite (Zlength_sublist a b (sublist D (D + b) L)) by (rewrite HI; lia).
  rewrite (Zlength_sublist (D + a) (D + b) L) by lia. split; [ lia | ].
  intros i Hi. rewrite Znth_sublist by lia. rewrite Znth_sublist by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma slot_to_undef : forall x L, hdr_slot x 32 L |-- UCharArray.undef_full x 32.
Proof. intros. unfold hdr_slot. apply UCharArray.full_to_undef_full. Qed.

(* remainder block: the first 4n bytes of the header slot are overwritten, the rest is kept *)
Lemma slot_split : forall x n (L : list Z), 0 <= n <= 8 ->
  hdr_slot x 32 L |-- UCharArray.undef_full x (4 * n) ** hdr_keep (x + 4 * n * 1) (32 - 4 * n) (sublist (4 * n) 32 L).
Proof.
  intros x n L Hn. unfold hdr_slot, hdr_keep.
  sep_apply (UCharArray.full_split_to_full x (4 * n) 32 L ltac:(lia)).
  rewrite sizeof_uchar.
  sep_apply (UCharArray.full_to_undef_full x (4 * n) (sublist 0 (4 * n) L)).
  entailer!.
Qed.


Lemma sep_swap : forall A B C : Assertion, A ** (B ** C) |-- B ** (A ** C).
Proof. intros. entailer!. Qed.

Lemma sep_perm4 : forall A B C D : Assertion, A ** (B ** (C ** D)) |-- C ** (A ** (B ** D)).
Proof. intros. entailer!. Qed.

Lemma perm_a : forall A B C D : Assertion, ((A ** B) ** C) ** D |-- ((B ** A) ** C) ** D.
Proof. intros. entailer!. Qed.

Lemma sub_sub2 : forall (L : list Z) D E a b, 0 <= D -> 0 <= a <= b -> D + b <= E -> E <= Zlength L ->
  sublist a b (sublist D E L) = sublist (D + a) (D + b) L.
Proof.
  intros L D E a b HD Hab HE HL.
  assert (HI : Zlength (sublist D E L) = E - D) by (rewrite Zlength_sublist by lia; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite (Zlength_sublist a b (sublist D E L)) by (rewrite HI; lia).
  rewrite (Zlength_sublist (D + a) (D + b) L) by lia. split; [ lia | ].
  intros i Hi. rewrite Znth_sublist by lia. rewrite Znth_sublist by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma uc_split_m : forall x n k m (l : list Z), 0 <= n -> 0 <= k -> m = n + k ->
  UCharArray.full x m l |-- UCharArray.full x n (sublist 0 n l) ** UCharArray.full (x + n) k (sublist n m l).
Proof.
  intros. subst m.
  pose proof (UCharArray.full_split_to_full x n (n + k) l ltac:(lia)) as Hm.
  rewrite sizeof_uchar in Hm. replace (n * 1) with n in Hm by lia. replace (n + k - n) with k in Hm by lia.
  exact Hm.
Qed.

Lemma sub_app_l : forall (A B : list Z), sublist 0 (Zlength A) (A ++ B) = A.
Proof.
  intros. apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by (rewrite Zlength_app; pose proof (Zlength_nonneg A); pose proof (Zlength_nonneg B); lia).
  split; [ lia | ]. intros i Hi.
  rewrite Znth_sublist by lia. rewrite app_Znth1 by lia. f_equal. lia.
Qed.

Lemma sub_app_r : forall (A B : list Z), sublist (Zlength A) (Zlength A + Zlength B) (A ++ B) = B.
Proof.
  intros. apply (proj2 (list_eq_ext _ _ 0)).
  pose proof (Zlength_nonneg A). pose proof (Zlength_nonneg B).
  rewrite Zlength_sublist by (rewrite Zlength_app; lia).
  split; [ lia | ]. intros i Hi.
  rewrite Znth_sublist by lia. rewrite app_Znth2 by lia. f_equal. lia.
Qed.

(* the inverse of [block_merge]: the output buffer at the start of a block is split into the finished prefix, the
   header slot, the (undefined) K payload and the untouched rest *)
Lemma block_split : forall ob (REF O0 : list Z) D PAYv NT,
  0 <= D -> 32 <= PAYv -> D + PAYv <= NT -> D <= Zlength REF -> Zlength O0 = NT ->
  out_buf ob NT (pbuf REF O0 D) |--
  out_done ob D (sublist 0 D REF) ** hdr_slot (ob + D) 32 (sublist D (D + 32) O0) **
  UCharArray.undef_full (ob + D + 32) (PAYv - 32) ** out_rest (ob + D + PAYv) (NT - D - PAYv) (sublist (D + PAYv) NT O0).
Proof.
  intros ob REF O0 D PAYv NT H0 Hp Hn HR HO.
  unfold out_buf, out_done, hdr_slot, out_rest, pbuf. rewrite HO.
  assert (LA : Zlength (sublist 0 D REF) = D) by (rewrite Zlength_sublist by lia; lia).
  assert (LB : Zlength (sublist D NT O0) = NT - D) by (rewrite Zlength_sublist by lia; lia).
  sep_apply (uc_split_m ob D (NT - D) NT (sublist 0 D REF ++ sublist D NT O0) ltac:(lia) ltac:(lia) ltac:(lia)).
  assert (E1 : sublist 0 D (sublist 0 D REF ++ sublist D NT O0) = sublist 0 D REF).
  { pose proof (sub_app_l (sublist 0 D REF) (sublist D NT O0)) as Hx. rewrite LA in Hx. exact Hx. }
  assert (E2 : sublist D NT (sublist 0 D REF ++ sublist D NT O0) = sublist D NT O0).
  { pose proof (sub_app_r (sublist 0 D REF) (sublist D NT O0)) as Hx. rewrite LA, LB in Hx.
    replace (D + (NT - D)) with NT in Hx by lia. exact Hx. }
  rewrite E1, E2.
  sep_apply (uc_split_m (ob + D) 32 (NT - D - 32) (NT - D) (sublist D NT O0) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (sub_sub2 O0 D NT 0 32) by lia.
  rewrite (sub_sub2 O0 D NT 32 (NT - D)) by lia.
  replace (D + 0) with D by lia. replace (D + 32) with (D + 32) by lia. replace (D + (NT - D)) with NT by lia.
  sep_apply (uc_split_m (ob + D + 32) (PAYv - 32) (NT - D - PAYv) (NT - D - 32) (sublist (D + 32) NT O0) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (sub_sub2 O0 (D + 32) NT 0 (PAYv - 32)) by lia.
  rewrite (sub_sub2 O0 (D + 32) NT (PAYv - 32) (NT - D - 32)) by lia.
  replace (D + 32 + 0) with (D + 32) by lia. replace (D + 32 + (PAYv - 32)) with (D + PAYv) by lia.
  replace (D + 32 + (NT - D - 32)) with NT by lia.
  sep_apply (UCharArray.full_to_undef_full (ob + D + 32) (PAYv - 32) (sublist (D + 32) (D + PAYv) O0)).
  replace (ob + D * 1) with (ob + D) by lia.
  replace (ob + D + 32 + (PAYv - 32)) with (ob + D + PAYv) by lia.
  entailer!.
Qed.

Lemma assoc4 : forall A B C D : Assertion, A ** (B ** (C ** D)) |-- ((A ** B) ** C) ** D.
Proof. intros. entailer!. Qed.
