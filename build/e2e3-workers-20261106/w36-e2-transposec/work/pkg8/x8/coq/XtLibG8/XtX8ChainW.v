(* Windowed version of XtX8Chain.v: the stores write len (1..16) rows starting at row irow (the tail blocks of the x8 unit use len = 8, 4, 2, 1). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvxChain.
From XtLibG8 Require Import XtX8Net XtX8Chain.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

(* the value of byte k after the stores of the columns 15 .. c0 *)
Definition xt_PCvW (IN S0 : list Z) (BW OS g irow len rem : Z) (D : Z -> list Z) (c0 k : Z) : Z :=
  let j := xt_j BW OS k in let r := xt_r BW OS k in let cc := j - 16 * g in
  if (irow <=? r) && (r <? irow + len) &&
     (if c0 <=? rem then (c0 <=? cc) && (cc <=? rem) else (c0 <=? 15) && (cc =? rem))
  then Znth (r - irow) (D (if c0 <=? rem then cc else c0)) 0
  else Znth k S0 0.

Lemma xt_PC_ZnthW : forall IN S0 BW BH OS g irow len rem (D : Z -> list Z) m k,
  1 <= len -> 1 <= BW -> 1 <= BH -> 0 <= OS -> (BW = 1 \/ BH <= OS) -> 0 <= irow -> irow + len <= BH -> 0 <= rem -> rem <= 15 ->
  (forall c, 0 <= c <= 15 -> Zlength (D c) = len) -> 0 <= g -> 16 * g + rem < BW ->
  Zlength S0 = xt_nout 1 BW BH OS -> (m <= 16)%nat -> 0 <= k < xt_nout 1 BW BH OS ->
  Znth k (xt_PC S0 g OS irow rem D m) 0 = xt_PCvW IN S0 BW OS g irow len rem D (16 - Z.of_nat m) k.
Proof.
  intros IN S0 BW BH OS g irow len rem D m k Hlen HBW HBH HOS Hos Hir Hirn Hr0 Hr1 HD Hg Hgr HS Hm Hk.
  pose proof (xt_jr 1 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk) as (Hj & Hr & Hk' & Hb1 & Hb2).
  induction m as [| m IH].
  - cbn [xt_PC]. unfold xt_PCvW. cbv zeta. replace (16 - Z.of_nat 0) with 16 by reflexivity.
    assert (E1 : (16 <=? rem) = false) by (apply Z.leb_gt; lia). rewrite E1.
    assert (E2 : (16 <=? 15) = false) by reflexivity. rewrite E2. rewrite andb_false_l. rewrite andb_false_r. reflexivity.
  - assert (Hm' : (m <= 16)%nat) by lia. specialize (IH Hm').
    cbn [xt_PC]. rewrite Znth_xt_put by (rewrite Zlength_xt_PC; lia).
    set (c1 := 15 - Z.of_nat m) in *.
    assert (Hc1 : 0 <= c1 <= 15) by (subst c1; lia).
    rewrite (HD c1 Hc1). rewrite IH.
    replace (16 - Z.of_nat (S m)) with c1 by (subst c1; lia).
    replace (16 - Z.of_nat m) with (c1 + 1) by (subst c1; lia).
    pose proof (xt_membE 1 BW BH OS (16 * g + xt_min c1 rem) irow len k ltac:(lia) ltac:(destruct Hos; [left; assumption | right; lia]) HBW HBH HOS Hir ltac:(lia) Hirn
                  ltac:(unfold xt_min; destruct (rem <? c1) eqn:Eq; [apply Z.ltb_lt in Eq | apply Z.ltb_ge in Eq]; lia) Hk) as Hmem.
    unfold xt_win. replace (16 * g * OS + xt_min c1 rem * OS + irow) with ((16 * g + xt_min c1 rem) * OS + 1 * irow) by ring.
    replace ((16 * g + xt_min c1 rem) * OS + 1 * irow + len) with ((16 * g + xt_min c1 rem) * OS + 1 * irow + 1 * len) by ring.
    rewrite Hmem. unfold xt_PCvW. cbv zeta.
    remember (xt_j BW OS k) as j eqn:Hjj in *. remember (xt_r BW OS k) as r eqn:Hrr in *. rename Hk' into Hkk.
    unfold xt_min.
    destruct (rem <? c1) eqn:Ec; [apply Z.ltb_lt in Ec | apply Z.ltb_ge in Ec].
    + (* c1 > rem: the window is column rem *)
      destruct (j =? 16 * g + rem) eqn:Ej; destruct (irow <=? r) eqn:Ea; destruct (r <? irow + len) eqn:Eb;
      first [apply Z.eqb_eq in Ej | apply Z.eqb_neq in Ej]; first [apply Z.leb_le in Ea | apply Z.leb_gt in Ea]; first [apply Z.ltb_lt in Eb | apply Z.ltb_ge in Eb];
      cbn [andb];
      repeat match goal with
        | |- context [?a <=? ?b] => let E := fresh "E" in destruct (a <=? b) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E]
        | |- context [?a <? ?b] => let E := fresh "E" in destruct (a <? b) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]
        | |- context [?a =? ?b] => let E := fresh "E" in destruct (a =? b) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]
      end;
      cbn [andb orb]; repeat rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l; cbn [andb orb]; cbv iota;
      first [ reflexivity | (exfalso; lia)
            | (match goal with |- Znth ?x (D ?c) 0 = Znth ?y (D ?d) 0 => replace x with y by (rewrite Hkk, ?Ej; lia); replace c with d by lia; reflexivity end) ].
    + (* c1 <= rem *)
      destruct (j =? 16 * g + c1) eqn:Ej; destruct (irow <=? r) eqn:Ea; destruct (r <? irow + len) eqn:Eb;
      first [apply Z.eqb_eq in Ej | apply Z.eqb_neq in Ej]; first [apply Z.leb_le in Ea | apply Z.leb_gt in Ea]; first [apply Z.ltb_lt in Eb | apply Z.ltb_ge in Eb];
      cbn [andb];
      repeat match goal with
        | |- context [?a <=? ?b] => let E := fresh "E" in destruct (a <=? b) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E]
        | |- context [?a <? ?b] => let E := fresh "E" in destruct (a <? b) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]
        | |- context [?a =? ?b] => let E := fresh "E" in destruct (a =? b) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]
      end;
      cbn [andb orb]; repeat rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l; cbn [andb orb]; cbv iota;
      first [ reflexivity | (exfalso; lia)
            | (match goal with |- Znth ?x (D ?c) 0 = Znth ?y (D ?d) 0 => replace x with y by (rewrite Hkk, ?Ej; lia); replace c with d by lia; reflexivity end) ].
Qed.


Definition xt_colL (IN : list Z) (is jc irow len : Z) : list Z := xt_gen len (fun m => Znth ((irow + m) * is + jc) IN 0).

Lemma Zlength_xt_colL : forall IN is jc irow len, 0 <= len -> Zlength (xt_colL IN is jc irow len) = len.
Proof. intros. unfold xt_colL. apply Zlength_xt_gen. lia. Qed.

Lemma xt_chainW : forall IN OLD BW BH IS OS g irow len rem (D : Z -> list Z),
  1 <= len -> 1 <= BW -> 1 <= BH -> 0 <= OS -> (BW = 1 \/ BH <= OS) -> 0 <= irow -> irow + len <= BH -> 0 <= rem -> rem <= 15 ->
  (forall c, 0 <= c <= 15 -> Zlength (D c) = len) -> 0 <= g -> 16 * g + rem < BW -> (rem = 15 \/ 16 * g + rem = BW - 1) ->
  Zlength OLD = xt_nout 1 BW BH OS ->
  (forall c, 0 <= c <= rem -> D c = xt_colL IN IS (16 * g + c) irow len) ->
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow) g OS irow rem D 16 = xt_part 1 16 IN OLD BW BH IS OS (16 * g) (irow + len).
Proof.
  intros IN OLD BW BH IS OS g irow len rem D Hlen HBW HBH HOS Hos Hir Hirn Hr0 Hr1 HD Hg Hgr Hrem HL HDc.
  apply xt_gen_ext.
  - rewrite Zlength_xt_PC, !Zlength_xt_part. reflexivity.
  - intros k Hk. rewrite Zlength_xt_PC, Zlength_xt_part in Hk.
    assert (Hk' : 0 <= k < xt_nout 1 BW BH OS) by lia.
    rewrite (xt_PC_ZnthW IN (xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow) BW BH OS g irow len rem D 16 k) by (first [ lia | assumption | (rewrite Zlength_xt_part; lia) ]).
    pose proof (xt_jr 1 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk') as (Hj & Hr & Hkk & Hb1 & Hb2).
    rewrite Znth_xt_part by lia. unfold xt_PCvW. cbv zeta.
    replace (16 - Z.of_nat 16) with 0 by reflexivity.
    rewrite Znth_xt_part by lia.
    cbv zeta.
    remember (xt_j BW OS k) as j eqn:Hjj in *. remember (xt_r BW OS k) as r eqn:Hrr in *.
    rewrite !Z.div_1_r, !Z.mod_1_r.
    unfold xt_done.
    repeat match goal with
      | |- context [?a <=? ?b] => let E := fresh "E" in destruct (a <=? b) eqn:E; [apply Z.leb_le in E | apply Z.leb_gt in E]
      | |- context [?a <? ?b] => let E := fresh "E" in destruct (a <? b) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]
      | |- context [?a =? ?b] => let E := fresh "E" in destruct (a =? b) eqn:E; [apply Z.eqb_eq in E | apply Z.eqb_neq in E]
    end;
    cbn [andb orb]; repeat rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l; cbn [andb orb]; cbv iota;
    first [ reflexivity | (exfalso; lia)
          | (match goal with |- Znth ?x (D ?c) 0 = Znth ?y IN 0 =>
               rewrite (HDc c ltac:(lia)); unfold xt_colL; rewrite Znth_xt_gen by lia; f_equal; lia end) ].
Qed.
