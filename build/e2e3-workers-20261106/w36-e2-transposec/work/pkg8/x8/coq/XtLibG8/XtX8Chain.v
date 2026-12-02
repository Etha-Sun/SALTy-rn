(* The chain of the sixteen stores of one 16-row strip of the x8 unit (E = 1, tile of 16 columns).
   Column c >= rem + 1 of the group (rem = min(BW - 16 g - 1, 15)) is aliased to column rem; its store is overwritten by the store of column rem. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvxChain.
From XtLibG8 Require Import XtX8Net.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_win (g OS irow rem c : Z) : Z := 16 * g * OS + xt_min c rem * OS + irow.

Fixpoint xt_PC (S0 : list Z) (g OS irow rem : Z) (D : Z -> list Z) (m : nat) : list Z :=
  match m with
  | O => S0
  | S m' => xt_put (xt_PC S0 g OS irow rem D m') (xt_win g OS irow rem (15 - Z.of_nat m')) (D (15 - Z.of_nat m'))
  end.

Lemma Zlength_xt_PC : forall S0 g OS irow rem D m, Zlength (xt_PC S0 g OS irow rem D m) = Zlength S0.
Proof. intros. induction m; simpl; [reflexivity | rewrite Zlength_xt_put; assumption]. Qed.

(* the value of byte k after the stores of the columns 15 .. c0 *)
Definition xt_PCv (IN S0 : list Z) (BW OS g irow rem : Z) (D : Z -> list Z) (c0 k : Z) : Z :=
  let j := xt_j BW OS k in let r := xt_r BW OS k in let cc := j - 16 * g in
  if (irow <=? r) && (r <? irow + 16) &&
     (if c0 <=? rem then (c0 <=? cc) && (cc <=? rem) else (c0 <=? 15) && (cc =? rem))
  then Znth (r - irow) (D (if c0 <=? rem then cc else c0)) 0
  else Znth k S0 0.

Lemma xt_PC_Znth : forall IN S0 BW BH OS g irow rem (D : Z -> list Z) m k,
  1 <= BW -> 1 <= BH -> 0 <= OS -> (BW = 1 \/ BH <= OS) -> 0 <= irow -> irow + 16 <= BH -> 0 <= rem -> rem <= 15 ->
  (forall c, 0 <= c <= 15 -> Zlength (D c) = 16) -> 0 <= g -> 16 * g + rem < BW ->
  Zlength S0 = xt_nout 1 BW BH OS -> (m <= 16)%nat -> 0 <= k < xt_nout 1 BW BH OS ->
  Znth k (xt_PC S0 g OS irow rem D m) 0 = xt_PCv IN S0 BW OS g irow rem D (16 - Z.of_nat m) k.
Proof.
  intros IN S0 BW BH OS g irow rem D m k HBW HBH HOS Hos Hir Hirn Hr0 Hr1 HD Hg Hgr HS Hm Hk.
  pose proof (xt_jr 1 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk) as (Hj & Hr & Hk' & Hb1 & Hb2).
  induction m as [| m IH].
  - cbn [xt_PC]. unfold xt_PCv. cbv zeta. replace (16 - Z.of_nat 0) with 16 by reflexivity.
    assert (E1 : (16 <=? rem) = false) by (apply Z.leb_gt; lia). rewrite E1.
    assert (E2 : (16 <=? 15) = false) by reflexivity. rewrite E2. rewrite andb_false_l. rewrite andb_false_r. reflexivity.
  - assert (Hm' : (m <= 16)%nat) by lia. specialize (IH Hm').
    cbn [xt_PC]. rewrite Znth_xt_put by (rewrite Zlength_xt_PC; lia).
    set (c1 := 15 - Z.of_nat m) in *.
    assert (Hc1 : 0 <= c1 <= 15) by (subst c1; lia).
    rewrite (HD c1 Hc1). rewrite IH.
    replace (16 - Z.of_nat (S m)) with c1 by (subst c1; lia).
    replace (16 - Z.of_nat m) with (c1 + 1) by (subst c1; lia).
    pose proof (xt_membE 1 BW BH OS (16 * g + xt_min c1 rem) irow 16 k ltac:(lia) ltac:(destruct Hos; [left; assumption | right; lia]) HBW HBH HOS Hir ltac:(lia) Hirn
                  ltac:(unfold xt_min; destruct (rem <? c1) eqn:Eq; [apply Z.ltb_lt in Eq | apply Z.ltb_ge in Eq]; lia) Hk) as Hmem.
    unfold xt_win. replace (16 * g * OS + xt_min c1 rem * OS + irow) with ((16 * g + xt_min c1 rem) * OS + 1 * irow) by ring.
    replace ((16 * g + xt_min c1 rem) * OS + 1 * irow + 16) with ((16 * g + xt_min c1 rem) * OS + 1 * irow + 1 * 16) by ring.
    rewrite Hmem. unfold xt_PCv. cbv zeta.
    remember (xt_j BW OS k) as j eqn:Hjj in *. remember (xt_r BW OS k) as r eqn:Hrr in *. rename Hk' into Hkk.
    unfold xt_min.
    destruct (rem <? c1) eqn:Ec; [apply Z.ltb_lt in Ec | apply Z.ltb_ge in Ec].
    + (* c1 > rem: the window is column rem *)
      destruct (j =? 16 * g + rem) eqn:Ej; destruct (irow <=? r) eqn:Ea; destruct (r <? irow + 16) eqn:Eb;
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
      destruct (j =? 16 * g + c1) eqn:Ej; destruct (irow <=? r) eqn:Ea; destruct (r <? irow + 16) eqn:Eb;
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

(* the bytes of 16 consecutive rows in column jc *)
Definition xt_col16 (IN : list Z) (is jc irow : Z) : list Z := xt_gen 16 (fun m => Znth ((irow + m) * is + jc) IN 0).

Lemma Zlength_xt_col16 : forall IN is jc irow, Zlength (xt_col16 IN is jc irow) = 16.
Proof. intros. unfold xt_col16. apply Zlength_xt_gen. lia. Qed.

Lemma xt_chain16 : forall IN OLD BW BH IS OS g irow rem (D : Z -> list Z),
  1 <= BW -> 1 <= BH -> 0 <= OS -> (BW = 1 \/ BH <= OS) -> 0 <= irow -> irow + 16 <= BH -> 0 <= rem -> rem <= 15 ->
  (forall c, 0 <= c <= 15 -> Zlength (D c) = 16) -> 0 <= g -> 16 * g + rem < BW -> (rem = 15 \/ 16 * g + rem = BW - 1) ->
  Zlength OLD = xt_nout 1 BW BH OS ->
  (forall c, 0 <= c <= rem -> D c = xt_col16 IN IS (16 * g + c) irow) ->
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow) g OS irow rem D 16 = xt_part 1 16 IN OLD BW BH IS OS (16 * g) (irow + 16).
Proof.
  intros IN OLD BW BH IS OS g irow rem D HBW HBH HOS Hos Hir Hirn Hr0 Hr1 HD Hg Hgr Hrem HL HDc.
  apply xt_gen_ext.
  - rewrite Zlength_xt_PC, !Zlength_xt_part. reflexivity.
  - intros k Hk. rewrite Zlength_xt_PC, Zlength_xt_part in Hk.
    assert (Hk' : 0 <= k < xt_nout 1 BW BH OS) by lia.
    rewrite (xt_PC_Znth IN (xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow) BW BH OS g irow rem D 16 k) by (first [ lia | assumption | (rewrite Zlength_xt_part; lia) ]).
    pose proof (xt_jr 1 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk') as (Hj & Hr & Hkk & Hb1 & Hb2).
    rewrite Znth_xt_part by lia. unfold xt_PCv. cbv zeta.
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
               rewrite (HDc c ltac:(lia)); unfold xt_col16; rewrite Znth_xt_gen by lia; f_equal; lia end) ].
Qed.

(* the stored bytes of the register v0_k of 16 loaded rows are the column 16 g + k of those rows *)
Lemma xt_nw_store : forall IN IS g irow k, xt_bytes IN = 1 -> 0 <= k < 16 ->
  x86_store_bytes_u (xt_nw (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 0 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 1 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 2 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 3 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 4 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 5 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 6 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 7 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 8 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 9 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 10 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 11 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 12 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 13 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 14 * IS)) (x86_mm_loadu_si128_b IN (16 * g + irow * IS + 15 * IS)) k) 16 = xt_col16 IN IS (16 * g + k) irow.
Proof.
  intros IN IS g irow k Hb Hk. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. rewrite Zlength_xt_col16. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia.
    rewrite x86_store_bytes_u_Znth by lia. rewrite xt_nw_xb by lia.
    unfold xt_col16. rewrite Znth_xt_gen by lia.
    xb_case16 m; cbv iota; rewrite loadb_xb by assumption; f_equal; ring.
Qed.
