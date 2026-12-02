(* Geometry of the eight stores of one strip of the x16 SSE2 transpose: o7 ... o0 in this order, o_c aliased to o0 when c >= block_width.
   The chain of eight xt_put equals xt_part with the strip rows added (xt_chain8). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition xt_mc (g w c : Z) : Z := 8 * g + xt_al c w 1.

Lemma xt_al_mul : forall c w os, xt_al c w os = xt_al c w 1 * os.
Proof. intros. unfold xt_al. destruct (c <? w); ring. Qed.

Lemma xt_Ic : forall g w c OS irow, 8 * g * OS + xt_al c w OS + 2 * irow = xt_mc g w c * OS + 2 * irow.
Proof. intros. unfold xt_mc. rewrite xt_al_mul. ring. Qed.

Lemma xt_mc_range : forall g w c BW, 0 <= c < 8 -> 0 <= g -> 8 * g < BW -> w = BW - 8 * g -> 0 <= xt_mc g w c < BW.
Proof. intros. unfold xt_mc, xt_al. destruct (c <? w) eqn:E; [apply Z.ltb_lt in E |apply Z.ltb_ge in E]; lia. Qed.

(* region membership of an output byte index *)
Lemma xt_memb : forall BW BH OS m irow n k,
  (BW = 1 \/ 2 * BH <= OS) -> 1 <= BW -> 1 <= BH -> 0 <= OS -> 0 <= irow -> 1 <= n -> irow + n <= BH ->
  0 <= m < BW -> 0 <= k < xt_nout 2 BW BH OS ->
  ((m * OS + 2 * irow <=? k) && (k <? m * OS + 2 * irow + 2 * n)) =
  ((xt_j BW OS k =? m) && (2 * irow <=? xt_r BW OS k) && (xt_r BW OS k <? 2 * irow + 2 * n)).
Proof.
  intros BW BH OS m irow n k Hos HBW HBH HOS Hir Hn Hirn Hm Hk.
  pose proof (xt_jr 2 BW BH OS k ltac:(lia) HBW HBH ltac:(destruct Hos; [left; assumption | right; lia]) Hk) as (Hj & Hr & Hk' & Hb1 & Hb2).
  remember (xt_j BW OS k) as j. remember (xt_r BW OS k) as r.
  apply eq_true_iff_eq. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq.
  destruct (Z.eq_dec BW 1) as [E | E].
  - destruct (Hb1 E) as [H1 H2]. assert (m = 0) by lia. subst m. split; intros; lia.
  - assert (HO : 2 * BH <= OS) by (destruct Hos; [lia | assumption]). pose proof (Hb2 E) as Hrl.
    split.
    + intros [H1 H2]. assert (Hjm : j = m); [| rewrite Hjm in Hk'; lia].
      destruct (Z.lt_trichotomy j m) as [Hl | [He | Hg]]; [| exact He |].
      * exfalso. assert (j * OS + OS <= m * OS) by nia. lia.
      * exfalso. assert ((m + 1) * OS <= j * OS) by nia. lia.
    + intros [[H1 H2] H3]. rewrite H1 in Hk'. lia.
Qed.

(* the last column group of the kernel: every column is done once the strip covers all remaining columns and all rows *)
Lemma xt_part_final2 : forall E W IN OLD bw bh is os jm, bw <= jm + W ->
  xt_part E W IN OLD bw bh is os jm bh = xt_result E IN OLD bw bh is os.
Proof.
  intros E W IN OLD bw bh is os jm Hjm. unfold xt_result. unfold xt_part. cbv zeta. apply xt_gen_congr. intros k Hk.
  destruct (xt_j bw os k <? bw) eqn:Ej; [| reflexivity].
  destruct (xt_r bw os k / E <? bh) eqn:Ei; [| reflexivity].
  apply Z.ltb_lt in Ej. apply Z.ltb_lt in Ei.
  assert (Hc1 : xt_done W jm bh (xt_j bw os k) (xt_r bw os k / E) = true).
  { unfold xt_done. apply orb_true_iff. destruct (Z.ltb_spec (xt_j bw os k) jm); [left; reflexivity |].
    right. apply andb_true_iff. split; apply Z.ltb_lt; lia. }
  assert (Hc2 : xt_done 1 bw 0 (xt_j bw os k) (xt_r bw os k / E) = true).
  { unfold xt_done. apply orb_true_iff. left. apply Z.ltb_lt. lia. }
  rewrite Hc1, Hc2. reflexivity.
Qed.

(* the window of the store of column c (aliased to column 0 when c >= w) lies inside the output *)
Lemma xt_al_bound : forall g w c BW OS, 0 <= g -> 8 * g < BW -> w = BW - 8 * g -> 0 <= c < 8 -> 0 <= OS ->
  0 <= 8 * g * OS + xt_al c w OS /\ 8 * g * OS + xt_al c w OS <= (BW - 1) * OS.
Proof.
  intros g w c BW OS Hg Hb Hw Hc HOS.
  rewrite xt_al_mul.
  assert (Hm : 0 <= 8 * g + xt_al c w 1 <= BW - 1) by (unfold xt_al; destruct (c <? w) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
  assert (E3 : 8 * g * OS + xt_al c w 1 * OS = (8 * g + xt_al c w 1) * OS) by ring.
  rewrite E3. split; nia.
Qed.
