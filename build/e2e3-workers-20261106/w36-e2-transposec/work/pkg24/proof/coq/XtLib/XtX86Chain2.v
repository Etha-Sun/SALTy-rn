(* The chain of the eight stores of one strip equals xt_part with the strip rows added. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Chain.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma xt_div2 : forall a b, 0 <= b < 2 -> (b + 2 * a) / 2 = a /\ (b + 2 * a) mod 2 = b.
Proof.
  intros a b Hb. replace (b + 2 * a) with (b + a * 2) by ring. rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  rewrite (Z.div_small b 2) by lia. rewrite (Z.mod_small b 2) by lia. lia.
Qed.

Lemma xt_col_Znth_row : forall IN IS jc irow n i cc m, m = 2 * (i - irow) + cc -> 0 <= cc < 2 -> irow <= i < irow + n ->
  Znth m (xt_col IN IS jc irow n) 0 = Znth (i * IS + 2 * jc + cc) IN 0.
Proof.
  intros IN IS jc irow n i cc m Hm Hcc Hi. unfold xt_col. rewrite Znth_xt_gen by lia.
  destruct (xt_div2 (i - irow) cc Hcc) as [H1 H2]. replace m with (cc + 2 * (i - irow)) by lia. rewrite H1, H2. f_equal. ring.
Qed.

(* decomposition of the row index of an output byte *)
Lemma xt_ri : forall r, 0 <= r -> r = 2 * (r / 2) + r mod 2 /\ 0 <= r mod 2 < 2.
Proof. intros r Hr. pose proof (Z.div_mod r 2 ltac:(lia)). pose proof (Z.mod_pos_bound r 2 ltac:(lia)). lia. Qed.

Ltac bres :=
  repeat match goal with
    | |- context [?a <? ?b] => first [ rewrite (proj2 (Z.ltb_lt a b) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge a b) ltac:(lia)) ]
    | |- context [?a <=? ?b] => first [ rewrite (proj2 (Z.leb_le a b) ltac:(lia)) | rewrite (proj2 (Z.leb_gt a b) ltac:(lia)) ]
    | |- context [?a =? ?b] => first [ rewrite (proj2 (Z.eqb_eq a b) ltac:(lia)) | rewrite (proj2 (Z.eqb_neq a b) ltac:(lia)) ]
  end; cbn [andb orb negb]; cbv iota.

Lemma xt_chain8 : forall IN OLD BW BH IS OS g w irow n D0 D1 D2 D3 D4 D5 D6 D7,
  (BW = 1 \/ 2 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> Zlength OLD = xt_nout 2 BW BH OS ->
  0 <= g -> 8 * g < BW -> w = BW - 8 * g -> 0 <= irow -> 1 <= n -> irow + n <= BH ->
  D0 = xt_col IN IS (8 * g + 0) irow n -> D1 = xt_col IN IS (8 * g + 1) irow n -> D2 = xt_col IN IS (8 * g + 2) irow n ->
  D3 = xt_col IN IS (8 * g + 3) irow n -> D4 = xt_col IN IS (8 * g + 4) irow n -> D5 = xt_col IN IS (8 * g + 5) irow n ->
  D6 = xt_col IN IS (8 * g + 6) irow n -> D7 = xt_col IN IS (8 * g + 7) irow n ->
  xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_part 2 8 IN OLD BW BH IS OS (8 * g) irow)
    (8 * g * OS + xt_al 7 w OS + 2 * irow) D7) (8 * g * OS + xt_al 6 w OS + 2 * irow) D6) (8 * g * OS + xt_al 5 w OS + 2 * irow) D5)
    (8 * g * OS + xt_al 4 w OS + 2 * irow) D4) (8 * g * OS + xt_al 3 w OS + 2 * irow) D3) (8 * g * OS + xt_al 2 w OS + 2 * irow) D2)
    (8 * g * OS + xt_al 1 w OS + 2 * irow) D1) (8 * g * OS + xt_al 0 w OS + 2 * irow) D0
  = xt_part 2 8 IN OLD BW BH IS OS (8 * g) (irow + n).
Proof.
  intros IN OLD BW BH IS OS g w irow n D0 D1 D2 D3 D4 D5 D6 D7 Hos HBW HBH HOS HL Hg Hgw Hw Hir Hn Hirn E0 E1 E2 E3 E4 E5 E6 E7.
  assert (HDl : forall jc, Zlength (xt_col IN IS jc irow n) = 2 * n) by (intros; unfold xt_col; apply Zlength_xt_gen; lia).
  subst D0 D1 D2 D3 D4 D5 D6 D7.
  apply xt_gen_ext.
  - rewrite !Zlength_xt_put, !Zlength_xt_part. reflexivity.
  - intros k Hk. rewrite !Zlength_xt_put, Zlength_xt_part in Hk.
    assert (Hk' : 0 <= k < xt_nout 2 BW BH OS) by lia.
    repeat rewrite Znth_xt_put by (rewrite ?Zlength_xt_put, ?Zlength_xt_part; lia).
    rewrite !HDl, !xt_Ic.
    rewrite !(xt_memb BW BH OS _ irow n k) by first [ assumption | lia | (apply xt_mc_range; lia) | idtac ].
    repeat rewrite Znth_xt_part by lia. cbv zeta.
    pose proof (xt_jr 2 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk') as (Hj & Hr & Hk2 & Hb1 & Hb2).
    remember (xt_j BW OS k) as j eqn:Ej in *. remember (xt_r BW OS k) as r eqn:Er in *.
    pose proof (xt_ri r Hr) as (Hri & Hcc).
    remember (r / 2) as i eqn:Ei in *. remember (r mod 2) as cc eqn:Ecc in *.
    clear Ej Er Ei Ecc.
    unfold xt_done, xt_mc, xt_al.
    assert (Hwc : w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/ 8 <= w) by lia.
    assert (Hjc : j < 8 * g \/ j = 8 * g + 0 \/ j = 8 * g + 1 \/ j = 8 * g + 2 \/ j = 8 * g + 3 \/ j = 8 * g + 4 \/ j = 8 * g + 5 \/ j = 8 * g + 6 \/ j = 8 * g + 7 \/ 8 * g + 8 <= j) by lia.
    destruct Hwc as [Hw1 | [Hw1 | [Hw1 | [Hw1 | [Hw1 | [Hw1 | [Hw1 | Hw1]]]]]]];
    destruct Hjc as [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | Hj1]]]]]]]]];
    try (subst j);
    destruct (2 * irow <=? r) eqn:Ea; destruct (r <? 2 * irow + 2 * n) eqn:Eb;
    first [apply Z.leb_le in Ea | apply Z.leb_gt in Ea]; first [apply Z.ltb_lt in Eb | apply Z.ltb_ge in Eb];
    bres;
    first [ reflexivity | (exfalso; lia)
          | (match goal with |- Znth ?m (xt_col ?IN0 ?IS0 ?jc ?irow0 ?n0) 0 = _ =>
                rewrite (xt_col_Znth_row IN0 IS0 jc irow0 n0 i cc m) by (first [lia | nia]); reflexivity end) ].
Qed.
