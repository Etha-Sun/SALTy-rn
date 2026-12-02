(* The chain of the eight stores of one strip of the x24 kernel (four columns, each column in two pieces: bytes [0, a) and [a, a + n) of the
   3n-byte segment, a = 2n) equals xt_part with the strip rows added.  Column c >= w (columns left in the group) is aliased to column 0; its stores
   are overwritten by the stores of column 0 of the same piece (the stores are issued in the order c = 3, 2, 1, 0 within a piece). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Chain.
From XtLibG24 Require Import XtX24Defs.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_mc4 (g w c : Z) : Z := 4 * g + xt_al c w 1.

Lemma xt_Ic4 : forall g w c OS irow, 4 * g * OS + xt_al c w OS + 3 * irow = xt_mc4 g w c * OS + 3 * irow.
Proof. intros. unfold xt_mc4. rewrite xt_al_mul. ring. Qed.

Lemma xt_Ic4a : forall g w c OS irow a, 4 * g * OS + xt_al c w OS + 3 * irow + a = xt_mc4 g w c * OS + (3 * irow + a).
Proof. intros. unfold xt_mc4. rewrite xt_al_mul. ring. Qed.

Lemma xt_mc4_range : forall g w c BW, 0 <= c < 4 -> 0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= xt_mc4 g w c < BW.
Proof. intros. unfold xt_mc4, xt_al. destruct (c <? w) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia. Qed.

(* region membership of an output byte index: the window [m * OS + a, m * OS + a + L) *)
Lemma xt_membG : forall BW BH OS m a L k,
  (BW = 1 \/ 3 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> 0 <= a -> 0 <= L -> a + L <= 3 * BH ->
  0 <= m < BW -> 0 <= k < xt_nout 3 BW BH OS ->
  ((m * OS + a <=? k) && (k <? m * OS + a + L)) =
  ((xt_j BW OS k =? m) && (a <=? xt_r BW OS k) && (xt_r BW OS k <? a + L)).
Proof.
  intros BW BH OS m a L k Hos HBW HBH HOS Ha HL Haa Hm Hk.
  pose proof (xt_jr 3 BW BH OS k ltac:(lia) HBW HBH Hos Hk) as (Hj & Hr & Hk' & Hb1 & Hb2).
  remember (xt_j BW OS k) as j. remember (xt_r BW OS k) as r.
  apply eq_true_iff_eq. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq.
  destruct (Z.eq_dec BW 1) as [E | E].
  - destruct (Hb1 E) as [H1 H2]. assert (m = 0) by lia. subst m. split; intros; lia.
  - assert (HO : 3 * BH <= OS) by (destruct Hos; [lia | assumption]). pose proof (Hb2 E) as Hrl.
    split.
    + intros [H1 H2]. assert (Hjm : j = m); [| rewrite Hjm in Hk'; lia].
      destruct (Z.lt_trichotomy j m) as [Hl | [He | Hg]]; [| exact He |].
      * exfalso. assert (j * OS + OS <= m * OS) by nia. lia.
      * exfalso. assert ((m + 1) * OS <= j * OS) by nia. lia.
    + intros [[H1 H2] H3]. rewrite H1 in Hk'. lia.
Qed.

Lemma xt_membG' : forall BW BH OS m a L k,
  (BW = 1 \/ 3 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> 0 <= a -> 0 <= L -> a + L <= 3 * BH ->
  0 <= m < BW -> 0 <= k < xt_nout 3 BW BH OS ->
  ((m * OS + a <=? k) && (k <? m * OS + (a + L))) =
  ((xt_j BW OS k =? m) && (a <=? xt_r BW OS k) && (xt_r BW OS k <? a + L)).
Proof. intros. rewrite Z.add_assoc. apply (xt_membG BW BH OS m a L k); assumption. Qed.

Lemma xt_div3 : forall a b, 0 <= b < 3 -> (b + 3 * a) / 3 = a /\ (b + 3 * a) mod 3 = b.
Proof.
  intros a b Hb. replace (b + 3 * a) with (b + a * 3) by ring. rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  rewrite (Z.div_small b 3) by lia. rewrite (Z.mod_small b 3) by lia. lia.
Qed.

Lemma xt_ri3 : forall r, 0 <= r -> r = 3 * (r / 3) + r mod 3 /\ 0 <= r mod 3 < 3.
Proof. intros r Hr. pose proof (Z.div_mod r 3 ltac:(lia)). pose proof (Z.mod_pos_bound r 3 ltac:(lia)). lia. Qed.

Lemma Zlength_xt_cols : forall IN is jc irow off len, 0 <= len -> Zlength (xt_cols IN is jc irow off len) = len.
Proof. intros. unfold xt_cols. apply Zlength_xt_gen. lia. Qed.

Lemma xt_cols_Znth_row : forall IN IS jc irow off len i cc m, off + m = 3 * (i - irow) + cc -> 0 <= cc < 3 -> 0 <= m < len ->
  Znth m (xt_cols IN IS jc irow off len) 0 = Znth (i * IS + 3 * jc + cc) IN 0.
Proof.
  intros IN IS jc irow off len i cc m Hm Hcc Hml. unfold xt_cols. rewrite Znth_xt_gen by lia. unfold xt_sx.
  destruct (xt_div3 (i - irow) cc Hcc) as [H1 H2]. replace (off + m) with (cc + 3 * (i - irow)) by lia. rewrite H1, H2. f_equal. ring.
Qed.

Ltac bres3 :=
  repeat match goal with
    | |- context [?a <? ?b] => first [ rewrite (proj2 (Z.ltb_lt a b) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge a b) ltac:(lia)) ]
    | |- context [?a <=? ?b] => first [ rewrite (proj2 (Z.leb_le a b) ltac:(lia)) | rewrite (proj2 (Z.leb_gt a b) ltac:(lia)) ]
    | |- context [?a =? ?b] => first [ rewrite (proj2 (Z.eqb_eq a b) ltac:(lia)) | rewrite (proj2 (Z.eqb_neq a b) ltac:(lia)) ]
  end; cbn [andb orb negb]; cbv iota.

Lemma xt_chain24 : forall IN OLD BW BH IS OS g w irow n a,
  (BW = 1 \/ 3 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> Zlength OLD = xt_nout 3 BW BH OS ->
  0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= irow -> 1 <= n -> irow + n <= BH -> a = 2 * n ->
  xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_put (xt_part 3 4 IN OLD BW BH IS OS (4 * g) irow)
    (4 * g * OS + xt_al 3 w OS + 3 * irow) (xt_cols IN IS (4 * g + 3) irow 0 a))
    (4 * g * OS + xt_al 2 w OS + 3 * irow) (xt_cols IN IS (4 * g + 2) irow 0 a))
    (4 * g * OS + xt_al 1 w OS + 3 * irow) (xt_cols IN IS (4 * g + 1) irow 0 a))
    (4 * g * OS + xt_al 0 w OS + 3 * irow) (xt_cols IN IS (4 * g + 0) irow 0 a))
    (4 * g * OS + xt_al 3 w OS + 3 * irow + a) (xt_cols IN IS (4 * g + 3) irow a n))
    (4 * g * OS + xt_al 2 w OS + 3 * irow + a) (xt_cols IN IS (4 * g + 2) irow a n))
    (4 * g * OS + xt_al 1 w OS + 3 * irow + a) (xt_cols IN IS (4 * g + 1) irow a n))
    (4 * g * OS + xt_al 0 w OS + 3 * irow + a) (xt_cols IN IS (4 * g + 0) irow a n)
  = xt_part 3 4 IN OLD BW BH IS OS (4 * g) (irow + n).
Proof.
  intros IN OLD BW BH IS OS g w irow n a Hos HBW HBH HOS HL Hg Hgw Hw Hir Hn Hirn Ha.
  apply xt_gen_ext.
  - rewrite !Zlength_xt_put, !Zlength_xt_part. reflexivity.
  - intros k Hk. rewrite !Zlength_xt_put, Zlength_xt_part in Hk.
    assert (Hk' : 0 <= k < xt_nout 3 BW BH OS) by lia.
    repeat rewrite Znth_xt_put by (rewrite ?Zlength_xt_put, ?Zlength_xt_part, ?Zlength_xt_cols; lia).
    rewrite !Zlength_xt_cols by lia.
    rewrite !xt_Ic4a. rewrite !xt_Ic4.
    rewrite !(xt_membG' BW BH OS _ (3 * irow) a k) by first [ assumption | lia | (apply xt_mc4_range; lia) | idtac ].
    rewrite !(xt_membG BW BH OS _ (3 * irow + a) n k) by first [ assumption | lia | (apply xt_mc4_range; lia) | idtac ].
    repeat rewrite Znth_xt_part by lia. cbv zeta.
    pose proof (xt_jr 3 BW BH OS k ltac:(lia) HBW HBH Hos Hk') as (Hj & Hr & Hk2 & Hb1 & Hb2).
    remember (xt_j BW OS k) as j eqn:Ej in *. remember (xt_r BW OS k) as r eqn:Er in *.
    pose proof (xt_ri3 r Hr) as (Hri & Hcc).
    remember (r / 3) as i eqn:Ei in *. remember (r mod 3) as cc eqn:Ecc in *.
    clear Ej Er Ei Ecc.
    unfold xt_done, xt_mc4, xt_al.
    assert (Hwc : w = 1 \/ w = 2 \/ w = 3 \/ 4 <= w) by lia.
    assert (Hjc : j < 4 * g \/ j = 4 * g + 0 \/ j = 4 * g + 1 \/ j = 4 * g + 2 \/ j = 4 * g + 3 \/ 4 * g + 4 <= j) by lia.
    assert (Hrg : r < 3 * irow \/ (3 * irow <= r /\ r < 3 * irow + a) \/ (3 * irow + a <= r /\ r < 3 * irow + a + n) \/ 3 * irow + a + n <= r) by lia.
    destruct Hwc as [Hw1 | [Hw1 | [Hw1 | Hw1]]];
    destruct Hjc as [Hj1 | [Hj1 | [Hj1 | [Hj1 | [Hj1 | Hj1]]]]];
    try (subst j);
    destruct Hrg as [Hr1 | [Hr1 | [Hr1 | Hr1]]];
    bres3;
    first [ reflexivity | (exfalso; lia)
          | (match goal with |- Znth ?m (xt_cols ?IN0 ?IS0 ?jc ?irow0 ?off0 ?len0) 0 = _ =>
                first [ (rewrite (xt_cols_Znth_row IN0 IS0 jc irow0 off0 len0 i cc m) by (first [lia | nia]); reflexivity) ] end) ].
Qed.
