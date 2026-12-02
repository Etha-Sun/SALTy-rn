(* Ghost updates retain observations even when inactive-row cursors overwrite
   a window that was already written by the last active row. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C03Bridge Require Import DomainAudit.
From C03Gemm Require Import GemmModel.
From C03Gemm Require Import OutputMemory.
Import ListNotations.
Local Open Scope Z_scope.
Definition mixed_good (n k:Z) (A W:list fp32) (L:list (option fp32)) (lo hi:fp32) :=
 Zlength L=n /\ forall col x, 0<=col<n -> Znth col L None=Some x ->
 observed_bits (bits32 x) (result k col A W lo hi).
Definition prefix_defined (p:Z) (L:list (option fp32)) :=
 forall col, 0<=col<p -> exists x, Znth col L None=Some x.
Definition window_good (k off width:Z) (A W Y:list fp32) (lo hi:fp32) :=
 Zlength Y=width /\ forall j, 0<=j<width ->
 observed_bits (ibits Y j) (result k (off+j) A W lo hi).
Lemma map_some_length : forall (Y:list fp32), Zlength (map (@Some fp32) Y)=Zlength Y.
Proof. intros. now rewrite !Zlength_correct,length_map. Qed.
Lemma map_some_nth : forall Y j, 0<=j<Zlength Y ->
 Znth j (map (@Some fp32) Y) None=Some (Znth j Y (of32 0)).
Proof.
 intros Y j H. unfold Znth.
 apply map_nth_len. rewrite Zlength_correct in H. lia.
Qed.
Lemma write_length : forall n off width L Y,
 Zlength L=n -> Zlength Y=width -> 0<=off -> 0<=width -> off+width<=n ->
 Zlength (row_write n off width L Y)=n.
Proof.
 intros. unfold row_write. rewrite !Zlength_app,map_some_length,!Zlength_sublist by lia. lia.
Qed.
Lemma write_left : forall n off width L Y col,
 Zlength L=n -> 0<=off -> 0<=width -> off+width<=n -> 0<=col<off ->
 Znth col (row_write n off width L Y) None=Znth col L None.
Proof.
 intros. unfold row_write. rewrite app_Znth1 by (rewrite Zlength_sublist;lia).
 rewrite Znth_sublist by lia. replace (col+0) with col by lia. reflexivity.
Qed.
Lemma write_middle : forall n off width L Y col,
 Zlength L=n -> Zlength Y=width -> 0<=off -> 0<=width -> off+width<=n -> off<=col<off+width ->
 Znth col (row_write n off width L Y) None=Some (Znth (col-off) Y (of32 0)).
Proof.
 intros. unfold row_write. rewrite app_Znth2 by (rewrite Zlength_sublist;lia).
 rewrite Zlength_sublist by lia. replace (off-0) with off by lia.
 rewrite app_Znth1 by (rewrite map_some_length;lia). apply map_some_nth. lia.
Qed.
Lemma write_right : forall n off width L Y col,
 Zlength L=n -> Zlength Y=width -> 0<=off -> 0<=width -> off+width<=n -> off+width<=col<n ->
 Znth col (row_write n off width L Y) None=Znth col L None.
Proof.
 intros. unfold row_write. rewrite app_Znth2 by (rewrite Zlength_sublist;lia).
 rewrite Zlength_sublist by lia. replace (off-0) with off by lia.
 rewrite app_Znth2 by (rewrite map_some_length;lia). rewrite map_some_length,H0.
 rewrite Znth_sublist by lia. replace (col-off-width+(off+width)) with col by lia. reflexivity.
Qed.
Theorem write_preserves_good : forall n k off width A W L Y lo hi,
 mixed_good n k A W L lo hi -> window_good k off width A W Y lo hi ->
 0<=off -> 0<=width -> off+width<=n ->
 mixed_good n k A W (row_write n off width L Y) lo hi.
Proof.
 intros n k off width A W L Y lo hi [HL OL] [HY OY] Ho Hw Hn.
 split; [apply write_length;assumption|]. intros col x Hcol E.
 destruct (Z_lt_ge_dec col off).
 - rewrite write_left in E by (try assumption;lia). now apply OL.
 - destruct (Z_lt_ge_dec col (off+width)).
   + rewrite write_middle in E by (try assumption;lia).
     inversion E;subst x. specialize (OY (col-off) ltac:(lia)).
     replace (off+(col-off)) with col in OY by lia. exact OY.
   + rewrite write_right in E by (try assumption;lia). now apply OL.
Qed.
Theorem write_preserves_prefix : forall n p off width L Y,
 Zlength L=n -> Zlength Y=width -> 0<=p<=n ->
 prefix_defined p L -> 0<=off<=p -> 0<=width -> off+width<=n ->
 prefix_defined (Z.max p (off+width)) (row_write n off width L Y).
Proof.
 intros n p off width L Y HL HY Hp Def Ho Hw Hn col Hcol.
 destruct (Z_lt_ge_dec col off).
 - rewrite write_left by (try assumption;lia). apply Def;lia.
 - destruct (Z_lt_ge_dec col (off+width)).
   + rewrite write_middle by (try assumption;lia). eexists;reflexivity.
   + rewrite write_right by (try assumption;lia). apply Def.
     destruct (Z_le_dec p (off+width)); [rewrite Z.max_r in Hcol by lia|rewrite Z.max_l in Hcol by lia];lia.
Qed.
Set Printing All.
Print Assumptions write_length.
Print Assumptions write_left.
Print Assumptions write_middle.
Print Assumptions write_right.
Print Assumptions write_preserves_good.
Print Assumptions write_preserves_prefix.
