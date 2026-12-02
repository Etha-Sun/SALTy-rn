(* Shorthand definitions of the x8 unit (small terms in the cut assertions) and their unfolding lemmas. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From XtLibG8 Require Import XtX8Net XtX8Chain XtX8ChainW.
Import ListNotations.
Local Open Scope Z_scope.

(* the row register r of a strip: 16 bytes at offset gb + (irow + r) * IS *)
Definition xt_LD (IN : list Z) (gb irow IS r : Z) : list Z := x86_mm_loadu_si128_b IN (gb + irow * IS + r * IS).

(* the register v0_c after the four unpack stages on the 16 loaded rows *)
Definition xt_nwM (IN : list Z) (gb irow IS c : Z) : list Z :=
  xt_nw (xt_LD IN gb irow IS 0) (xt_LD IN gb irow IS 1) (xt_LD IN gb irow IS 2) (xt_LD IN gb irow IS 3) (xt_LD IN gb irow IS 4) (xt_LD IN gb irow IS 5) (xt_LD IN gb irow IS 6) (xt_LD IN gb irow IS 7) (xt_LD IN gb irow IS 8) (xt_LD IN gb irow IS 9) (xt_LD IN gb irow IS 10) (xt_LD IN gb irow IS 11) (xt_LD IN gb irow IS 12) (xt_LD IN gb irow IS 13) (xt_LD IN gb irow IS 14) (xt_LD IN gb irow IS 15) c.

Definition xt_Dm (IN : list Z) (gb irow IS c : Z) : list Z := x86_store_bytes_u (xt_nwM IN gb irow IS c) 16.

(* the output after the stores of the columns 15, 14, .., 16 - n of the strip at row irow *)
Definition xt_pcM (IN OLD : list Z) (BW BH IS OS g irow rem n : Z) : list Z :=
  xt_PC (xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow) g OS irow rem (fun c => xt_Dm IN (16 * g) irow IS c) (Z.to_nat n).

Lemma xt_LD_unfold : forall IN gb irow IS r, xt_LD IN gb irow IS r = x86_mm_loadu_si128_b IN (gb + irow * IS + r * IS).
Proof. reflexivity. Qed.

Lemma xt_nwM_unfold : forall IN gb irow IS c, xt_nwM IN gb irow IS c = xt_nw (xt_LD IN gb irow IS 0) (xt_LD IN gb irow IS 1) (xt_LD IN gb irow IS 2) (xt_LD IN gb irow IS 3) (xt_LD IN gb irow IS 4) (xt_LD IN gb irow IS 5) (xt_LD IN gb irow IS 6) (xt_LD IN gb irow IS 7) (xt_LD IN gb irow IS 8) (xt_LD IN gb irow IS 9) (xt_LD IN gb irow IS 10) (xt_LD IN gb irow IS 11) (xt_LD IN gb irow IS 12) (xt_LD IN gb irow IS 13) (xt_LD IN gb irow IS 14) (xt_LD IN gb irow IS 15) c.
Proof. reflexivity. Qed.

Lemma xt_Dm_unfold : forall IN gb irow IS c, xt_Dm IN gb irow IS c = x86_store_bytes_u (xt_nwM IN gb irow IS c) 16.
Proof. reflexivity. Qed.

Lemma xt_pcM_S : forall IN OLD BW BH IS OS g irow rem n, 0 <= n -> n < 16 ->
  xt_pcM IN OLD BW BH IS OS g irow rem (n + 1) =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem n) (16 * g * OS + xt_min (15 - n) rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS (15 - n)) 16).
Proof.
  intros IN OLD BW BH IS OS g irow rem n H0 H1. unfold xt_pcM.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  cbn [xt_PC]. rewrite Z2Nat.id by lia. unfold xt_win. reflexivity.
Qed.

Lemma xt_pcM_0 : forall IN OLD BW BH IS OS g irow rem, xt_pcM IN OLD BW BH IS OS g irow rem 0 = xt_part 1 16 IN OLD BW BH IS OS (16 * g) irow.
Proof. reflexivity. Qed.

Lemma xt_Dm_col : forall IN IS gb irow c, xt_bytes IN = 1 -> 0 <= c < 16 -> xt_Dm IN gb irow IS c = xt_colL IN IS (gb + c) irow 16.
Proof.
  intros IN IS gb irow c Hb Hc. unfold xt_Dm, xt_nwM. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. rewrite Zlength_xt_colL by lia. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia.
    rewrite x86_store_bytes_u_Znth by lia. rewrite xt_nw_xb by lia.
    unfold xt_colL. rewrite Znth_xt_gen by lia.
    xb_case16 m; cbv iota; unfold xt_LD; rewrite loadb_xb by assumption; f_equal; ring.
Qed.

Lemma xt_pcM_16 : forall IN OLD BW BH IS OS g irow rem,
  1 <= BW -> 1 <= BH -> 0 <= OS -> (BW = 1 \/ BH <= OS) -> 0 <= irow -> irow + 16 <= BH -> 0 <= rem -> rem <= 15 ->
  0 <= g -> 16 * g + rem < BW -> (rem = 15 \/ 16 * g + rem = BW - 1) -> Zlength OLD = xt_nout 1 BW BH OS -> xt_bytes IN = 1 ->
  xt_pcM IN OLD BW BH IS OS g irow rem 16 = xt_part 1 16 IN OLD BW BH IS OS (16 * g) (irow + 16).
Proof.
  intros IN OLD BW BH IS OS g irow rem HBW HBH HOS Hos Hir Hirn Hr0 Hr1 Hg Hgr Hrem HL Hb.
  unfold xt_pcM. change (Z.to_nat 16) with 16%nat.
  apply (xt_chainW IN OLD BW BH IS OS g irow 16 rem (fun c => xt_Dm IN (16 * g) irow IS c) ltac:(lia) HBW HBH HOS Hos Hir Hirn Hr0 Hr1
    ltac:(intros c Hc; cbv beta; unfold xt_Dm; rewrite Zlength_x86_store_bytes_u by lia; reflexivity) Hg Hgr Hrem HL
    ltac:(intros c Hc; cbv beta; apply xt_Dm_col; [ assumption | lia ])).
Qed.

Lemma xt_pcM_S0 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 1 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 0) (16 * g * OS + xt_min 15 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 15) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 0 ltac:(lia) ltac:(lia)) as H.
  replace (0 + 1) with 1 in H by lia. rewrite H. replace (15 - 0) with 15 by lia. reflexivity.
Qed.

Lemma xt_pcM_S1 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 2 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 1) (16 * g * OS + xt_min 14 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 14) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 1 ltac:(lia) ltac:(lia)) as H.
  replace (1 + 1) with 2 in H by lia. rewrite H. replace (15 - 1) with 14 by lia. reflexivity.
Qed.

Lemma xt_pcM_S2 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 3 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 2) (16 * g * OS + xt_min 13 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 13) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 2 ltac:(lia) ltac:(lia)) as H.
  replace (2 + 1) with 3 in H by lia. rewrite H. replace (15 - 2) with 13 by lia. reflexivity.
Qed.

Lemma xt_pcM_S3 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 4 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 3) (16 * g * OS + xt_min 12 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 12) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 3 ltac:(lia) ltac:(lia)) as H.
  replace (3 + 1) with 4 in H by lia. rewrite H. replace (15 - 3) with 12 by lia. reflexivity.
Qed.

Lemma xt_pcM_S4 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 5 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 4) (16 * g * OS + xt_min 11 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 11) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 4 ltac:(lia) ltac:(lia)) as H.
  replace (4 + 1) with 5 in H by lia. rewrite H. replace (15 - 4) with 11 by lia. reflexivity.
Qed.

Lemma xt_pcM_S5 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 6 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 5) (16 * g * OS + xt_min 10 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 10) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 5 ltac:(lia) ltac:(lia)) as H.
  replace (5 + 1) with 6 in H by lia. rewrite H. replace (15 - 5) with 10 by lia. reflexivity.
Qed.

Lemma xt_pcM_S6 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 7 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 6) (16 * g * OS + xt_min 9 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 9) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 6 ltac:(lia) ltac:(lia)) as H.
  replace (6 + 1) with 7 in H by lia. rewrite H. replace (15 - 6) with 9 by lia. reflexivity.
Qed.

Lemma xt_pcM_S7 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 8 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 7) (16 * g * OS + xt_min 8 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 8) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 7 ltac:(lia) ltac:(lia)) as H.
  replace (7 + 1) with 8 in H by lia. rewrite H. replace (15 - 7) with 8 by lia. reflexivity.
Qed.

Lemma xt_pcM_S8 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 9 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 8) (16 * g * OS + xt_min 7 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 7) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 8 ltac:(lia) ltac:(lia)) as H.
  replace (8 + 1) with 9 in H by lia. rewrite H. replace (15 - 8) with 7 by lia. reflexivity.
Qed.

Lemma xt_pcM_S9 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 10 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 9) (16 * g * OS + xt_min 6 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 6) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 9 ltac:(lia) ltac:(lia)) as H.
  replace (9 + 1) with 10 in H by lia. rewrite H. replace (15 - 9) with 6 by lia. reflexivity.
Qed.

Lemma xt_pcM_S10 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 11 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 10) (16 * g * OS + xt_min 5 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 5) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 10 ltac:(lia) ltac:(lia)) as H.
  replace (10 + 1) with 11 in H by lia. rewrite H. replace (15 - 10) with 5 by lia. reflexivity.
Qed.

Lemma xt_pcM_S11 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 12 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 11) (16 * g * OS + xt_min 4 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 4) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 11 ltac:(lia) ltac:(lia)) as H.
  replace (11 + 1) with 12 in H by lia. rewrite H. replace (15 - 11) with 4 by lia. reflexivity.
Qed.

Lemma xt_pcM_S12 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 13 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 12) (16 * g * OS + xt_min 3 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 3) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 12 ltac:(lia) ltac:(lia)) as H.
  replace (12 + 1) with 13 in H by lia. rewrite H. replace (15 - 12) with 3 by lia. reflexivity.
Qed.

Lemma xt_pcM_S13 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 14 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 13) (16 * g * OS + xt_min 2 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 2) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 13 ltac:(lia) ltac:(lia)) as H.
  replace (13 + 1) with 14 in H by lia. rewrite H. replace (15 - 13) with 2 by lia. reflexivity.
Qed.

Lemma xt_pcM_S14 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 15 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 14) (16 * g * OS + xt_min 1 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 1) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 14 ltac:(lia) ltac:(lia)) as H.
  replace (14 + 1) with 15 in H by lia. rewrite H. replace (15 - 14) with 1 by lia. reflexivity.
Qed.

Lemma xt_pcM_S15 : forall IN OLD BW BH IS OS g irow rem,
  xt_pcM IN OLD BW BH IS OS g irow rem 16 =
  xt_put (xt_pcM IN OLD BW BH IS OS g irow rem 15) (16 * g * OS + xt_min 0 rem * OS + irow) (x86_store_bytes_u (xt_nwM IN (16 * g) irow IS 0) 16).
Proof.
  intros. pose proof (xt_pcM_S IN OLD BW BH IS OS g irow rem 15 ltac:(lia) ltac:(lia)) as H.
  replace (15 + 1) with 16 in H by lia. rewrite H. replace (15 - 15) with 0 by lia. reflexivity.
Qed.

Lemma Zlength_xt_pcM : forall IN OLD BW BH IS OS g irow rem n, Zlength (xt_pcM IN OLD BW BH IS OS g irow rem n) = Zlength OLD.
Proof. intros. unfold xt_pcM. rewrite Zlength_xt_PC, Zlength_xt_part. reflexivity. Qed.

Lemma Zlength_xt_Dm : forall IN gb irow IS c, Zlength (xt_Dm IN gb irow IS c) = 16.
Proof. intros. unfold xt_Dm. rewrite Zlength_x86_store_bytes_u by lia. reflexivity. Qed.
