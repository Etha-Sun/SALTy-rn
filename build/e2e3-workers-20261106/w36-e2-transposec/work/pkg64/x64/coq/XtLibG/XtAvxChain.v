(* Geometry of the AVX unit (E = 8, tile of 4 columns): the chain of four stores of one strip equals xt_part with the strip rows added.
   Column c >= w (columns left in the group) is aliased to column 0; its store is overwritten by the last store (column 0).  Ported from XtLib/XtX86Chain*.v. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Chain.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* byte data of one tile column, E = 8: rows irow .. irow+n-1 *)
Definition xt_col8 (IN : list Z) (is jc irow n : Z) : list Z :=
  xt_gen (8 * n) (fun m => Znth ((irow + m / 8) * is + 8 * jc + m mod 8) IN 0).

Lemma xt_membE : forall E BW BH OS m irow n k,
  1 <= E -> (BW = 1 \/ E * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> 0 <= irow -> 1 <= n -> irow + n <= BH ->
  0 <= m < BW -> 0 <= k < xt_nout E BW BH OS ->
  ((m * OS + E * irow <=? k) && (k <? m * OS + E * irow + E * n)) =
  ((xt_j BW OS k =? m) && (E * irow <=? xt_r BW OS k) && (xt_r BW OS k <? E * irow + E * n)).
Proof.
  intros E BW BH OS m irow n k HE Hos HBW HBH HOS Hir Hn Hirn Hm Hk.
  pose proof (xt_jr E BW BH OS k HE HBW HBH Hos Hk) as (Hj & Hr & Hk' & Hb1 & Hb2).
  remember (xt_j BW OS k) as j. remember (xt_r BW OS k) as r.
  apply eq_true_iff_eq. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq.
  destruct (Z.eq_dec BW 1) as [E1 | E1].
  - destruct (Hb1 E1) as [H1 H2]. assert (m = 0) by lia. subst m. split; intros; lia.
  - assert (HO : E * BH <= OS) by (destruct Hos; [lia | assumption]). pose proof (Hb2 E1) as Hrl.
    assert (HEb : E * irow + E * n <= E * BH) by nia.
    assert (HEc : 0 <= E * irow) by nia.
    split.
    + intros [H1 H2]. assert (Hjm : j = m); [| rewrite Hjm in Hk'; lia].
      destruct (Z.lt_trichotomy j m) as [Hl | [He | Hg]]; [| exact He |].
      * exfalso. assert (j * OS + OS <= m * OS) by nia. lia.
      * exfalso. assert ((m + 1) * OS <= j * OS) by nia. lia.
    + intros [[H1 H2] H3]. rewrite H1 in Hk'. lia.
Qed.

Definition xt_mc4 (g w c : Z) : Z := 4 * g + xt_al c w 1.

Lemma xt_Ic4 : forall g w c OS irow, 4 * g * OS + xt_al c w OS + 8 * irow = xt_mc4 g w c * OS + 8 * irow.
Proof. intros. unfold xt_mc4. rewrite xt_al_mul. ring. Qed.

Lemma xt_mc4_range : forall g w c BW, 0 <= c < 4 -> 0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= xt_mc4 g w c < BW.
Proof. intros. unfold xt_mc4, xt_al. destruct (c <? w) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.

Lemma xt_div8 : forall a b, 0 <= b < 8 -> (b + 8 * a) / 8 = a /\ (b + 8 * a) mod 8 = b.
Proof.
  intros a b Hb. replace (b + 8 * a) with (b + a * 8) by ring. rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  rewrite (Z.div_small b 8) by lia. rewrite (Z.mod_small b 8) by lia. lia.
Qed.

Lemma xt_col8_Znth_row : forall IN IS jc irow n i cc m, m = 8 * (i - irow) + cc -> 0 <= cc < 8 -> irow <= i < irow + n ->
  Znth m (xt_col8 IN IS jc irow n) 0 = Znth (i * IS + 8 * jc + cc) IN 0.
Proof.
  intros IN IS jc irow n i cc m Hm Hcc Hi. unfold xt_col8. rewrite Znth_xt_gen by lia.
  destruct (xt_div8 (i - irow) cc Hcc) as [H1 H2]. replace m with (cc + 8 * (i - irow)) by lia. rewrite H1, H2. f_equal. ring.
Qed.

Lemma xt_ri8 : forall r, 0 <= r -> r = 8 * (r / 8) + r mod 8 /\ 0 <= r mod 8 < 8.
Proof. intros r Hr. pose proof (Z.div_mod r 8 ltac:(lia)). pose proof (Z.mod_pos_bound r 8 ltac:(lia)). lia. Qed.

Lemma Zlength_xt_col8 : forall IN IS jc irow n, 0 <= n -> Zlength (xt_col8 IN IS jc irow n) = 8 * n.
Proof. intros. unfold xt_col8. apply Zlength_xt_gen. lia. Qed.

Ltac bres4 :=
  repeat match goal with
    | |- context [?a <? ?b] => first [ rewrite (proj2 (Z.ltb_lt a b) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge a b) ltac:(lia)) ]
    | |- context [?a <=? ?b] => first [ rewrite (proj2 (Z.leb_le a b) ltac:(lia)) | rewrite (proj2 (Z.leb_gt a b) ltac:(lia)) ]
    | |- context [?a =? ?b] => first [ rewrite (proj2 (Z.eqb_eq a b) ltac:(lia)) | rewrite (proj2 (Z.eqb_neq a b) ltac:(lia)) ]
  end; cbn [andb orb negb]; cbv iota.

Lemma xt_chain4 : forall IN OLD BW BH IS OS g w irow n D0 D1 D2 D3,
  (BW = 1 \/ 8 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> Zlength OLD = xt_nout 8 BW BH OS ->
  0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= irow -> 1 <= n -> irow + n <= BH ->
  Zlength D0 = 8 * n -> Zlength D1 = 8 * n -> Zlength D2 = 8 * n -> Zlength D3 = 8 * n ->
  D0 = xt_col8 IN IS (4 * g + 0) irow n ->
  (1 < w -> D1 = xt_col8 IN IS (4 * g + 1) irow n) -> (2 < w -> D2 = xt_col8 IN IS (4 * g + 2) irow n) -> (3 < w -> D3 = xt_col8 IN IS (4 * g + 3) irow n) ->
  xt_put (xt_put (xt_put (xt_put (xt_part 8 4 IN OLD BW BH IS OS (4 * g) irow)
    (4 * g * OS + xt_al 3 w OS + 8 * irow) D3) (4 * g * OS + xt_al 2 w OS + 8 * irow) D2)
    (4 * g * OS + xt_al 1 w OS + 8 * irow) D1) (4 * g * OS + xt_al 0 w OS + 8 * irow) D0
  = xt_part 8 4 IN OLD BW BH IS OS (4 * g) (irow + n).
Proof.
  intros IN OLD BW BH IS OS g w irow n D0 D1 D2 D3 Hos HBW HBH HOS HL Hg Hgw Hw Hir Hn Hirn L0 L1 L2 L3 E0 E1 E2 E3.
  apply xt_gen_ext.
  - rewrite !Zlength_xt_put, !Zlength_xt_part. reflexivity.
  - intros k Hk. rewrite !Zlength_xt_put, Zlength_xt_part in Hk.
    assert (Hk' : 0 <= k < xt_nout 8 BW BH OS) by lia.
    repeat rewrite Znth_xt_put by (rewrite ?Zlength_xt_put, ?Zlength_xt_part; lia).
    rewrite L0, L1, L2, L3, !xt_Ic4.
    rewrite !(xt_membE 8 BW BH OS _ irow n k) by first [ lia | assumption | (apply xt_mc4_range; lia) | idtac ].
    repeat rewrite Znth_xt_part by lia. cbv zeta.
    pose proof (xt_jr 8 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk') as (Hj & Hr & Hk2 & Hb1 & Hb2).
    remember (xt_j BW OS k) as j eqn:Ej in *. remember (xt_r BW OS k) as r eqn:Er in *.
    pose proof (xt_ri8 r Hr) as (Hri & Hcc).
    remember (r / 8) as i eqn:Ei in *. remember (r mod 8) as cc eqn:Ecc in *.
    clear Ej Er Ei Ecc.
    unfold xt_done, xt_mc4, xt_al.
    assert (Hwc : w = 1 \/ w = 2 \/ w = 3 \/ 4 <= w) by lia.
    assert (Hjc : j < 4 * g \/ j = 4 * g + 0 \/ j = 4 * g + 1 \/ j = 4 * g + 2 \/ j = 4 * g + 3 \/ 4 * g + 4 <= j) by lia.
    destruct Hwc as [Hw1 | [Hw1 | [Hw1 | Hw1]]];
    destruct Hjc as [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | Hj1]]]]];
    try (subst j);
    destruct (8 * irow <=? r) eqn:Ea; destruct (r <? 8 * irow + 8 * n) eqn:Eb;
    first [apply Z.leb_le in Ea | apply Z.leb_gt in Ea]; first [apply Z.ltb_lt in Eb | apply Z.ltb_ge in Eb];
    bres4;
    first [ reflexivity | (exfalso; lia)
          | (match goal with |- Znth ?m (?D) 0 = _ =>
                first [ (rewrite E0; rewrite (xt_col8_Znth_row IN IS _ irow n i cc m) by (first [lia | nia]); reflexivity)
                      | (rewrite (E1 ltac:(lia)); rewrite (xt_col8_Znth_row IN IS _ irow n i cc m) by (first [lia | nia]); reflexivity)
                      | (rewrite (E2 ltac:(lia)); rewrite (xt_col8_Znth_row IN IS _ irow n i cc m) by (first [lia | nia]); reflexivity)
                      | (rewrite (E3 ltac:(lia)); rewrite (xt_col8_Znth_row IN IS _ irow n i cc m) by (first [lia | nia]); reflexivity) ] end) ].
Qed.
