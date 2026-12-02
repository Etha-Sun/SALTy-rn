(* Tail of the x8 unit: lengths of the chains and of the stored data. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From XtLibG8 Require Import XtX8Net XtX8Chain XtX8ChainW XtX8Sh XtX8Tl XtX8Tc XtX8Td.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Zlength_xt_pcT8 : forall IN OLD BW BH IS OS g bh U rem n, Zlength (xt_pcT8 IN OLD BW BH IS OS g bh U rem n) = Zlength OLD.
Proof. intros. unfold xt_pcT8. rewrite Zlength_xt_PC. apply Zlength_xt_part. Qed.
Lemma Zlength_xt_pcT4 : forall IN OLD BW BH IS OS g bh U b8 rem n, Zlength (xt_pcT4 IN OLD BW BH IS OS g bh U b8 rem n) = Zlength OLD.
Proof. intros. unfold xt_pcT4. rewrite Zlength_xt_PC. apply Zlength_xt_part. Qed.
Lemma Zlength_xt_pcT2 : forall IN OLD BW BH IS OS g bh U b8 b4 rem n, Zlength (xt_pcT2 IN OLD BW BH IS OS g bh U b8 b4 rem n) = Zlength OLD.
Proof. intros. unfold xt_pcT2. rewrite Zlength_xt_PC. apply Zlength_xt_part. Qed.
Lemma Zlength_xt_pcT1 : forall IN OLD BW BH IS OS g bh U b8 b4 b2 rem n, Zlength (xt_pcT1 IN OLD BW BH IS OS g bh U b8 b4 b2 rem n) = Zlength OLD.
Proof. intros. unfold xt_pcT1. rewrite Zlength_xt_PC. apply Zlength_xt_part. Qed.

Lemma Zlength_xt_D8 : forall IN gb irow IS bh U c, Zlength (xt_D8 IN gb irow IS bh U c) = 8.
Proof. intros. unfold xt_D8. rewrite Zlength_x86_store_bytes_u by lia. reflexivity. Qed.
Lemma Zlength_xt_D4 : forall IN gb irow IS bh U b8 c, Zlength (xt_D4 IN gb irow IS bh U b8 c) = 4.
Proof. intros. unfold xt_D4. rewrite Zlength_le_bytes_u by lia. reflexivity. Qed.
Lemma Zlength_xt_D2 : forall IN gb irow IS bh U b8 b4 c, Zlength (xt_D2 IN gb irow IS bh U b8 b4 c) = 2.
Proof. intros. unfold xt_D2. rewrite Zlength_le_bytes_u by lia. reflexivity. Qed.
Lemma Zlength_xt_D1 : forall IN gb irow IS bh U b8 b4 b2 c, Zlength (xt_D1 IN gb irow IS bh U b8 b4 b2 c) = 1.
Proof. intros. unfold xt_D1. reflexivity. Qed.

Require Import XtLib.XtRvvMin XtLib.XtX86.
Lemma xt_rem_facts : forall BW g rem, 0 <= g -> 16 * g < BW -> rem = xt_min (BW - 16 * g - 1) 15 ->
  0 <= rem /\ rem <= 15 /\ 16 * g + rem < BW /\ (rem = 15 \/ 16 * g + rem = BW - 1).
Proof. intros BW g rem H0 H1 H. destruct (xt_min_spec (BW - 16 * g - 1) 15) as [[? E] | [? E]]; rewrite E in H; lia. Qed.

Lemma xt_land1_mod2 : forall bh, 0 <= bh -> Z.land bh 1 = bh mod 2.
Proof. intros. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(* the output/input resets of the kernel after the tail: BH = bh (mod 16) *)
Lemma xt_rd_tail : forall BH bh, 0 <= bh -> bh < 16 -> bh <= BH -> Z.rem (BH - bh) 16 = 0 ->
  xt_rd BH 16 = BH - bh /\ xt_rd BH 2 = BH - Z.land bh 1.
Proof.
  intros BH bh H0 H1 H2 H3.
  rewrite Z.rem_mod_nonneg in H3 by lia.
  apply Z.mod_divide in H3; [ | lia ]. destruct H3 as [k Hk].
  rewrite xt_land1_mod2 by lia. unfold xt_rd.
  assert (E16 : BH mod 16 = bh).
  { replace BH with (bh + k * 16) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (E2 : BH mod 2 = bh mod 2).
  { replace BH with (bh + (8 * k) * 2) by lia. rewrite Z.mod_add by lia. reflexivity. }
  rewrite E16, E2. split; reflexivity.
Qed.

(* the four tail blocks add up to bh *)
Lemma xt_bits16 : forall bh, 0 <= bh -> bh < 16 ->
  bh = Z.land bh 8 + Z.land bh 4 + Z.land bh 2 + Z.land bh 1 /\
  (Z.land bh 8 = 0 \/ Z.land bh 8 = 8) /\ (Z.land bh 4 = 0 \/ Z.land bh 4 = 4) /\ (Z.land bh 2 = 0 \/ Z.land bh 2 = 2) /\ (Z.land bh 1 = 0 \/ Z.land bh 1 = 1).
Proof. intros. apply bits16. lia. Qed.

(* case split only on the xt_min terms of the goal whose second argument is a variable (rem) *)
Ltac vc_ming := repeat match goal with
  | |- context [xt_min ?a ?r] => is_var r; let E := fresh "Hmin" in destruct (xt_min_spec a r) as [[? E] | [? E]]; rewrite E in *; clear E
  | H : context [xt_min ?a ?r] |- _ => is_var r; let E := fresh "Hmin" in destruct (xt_min_spec a r) as [[? E] | [? E]]; rewrite E in *; clear E
  end.

(* for each term  xt_min c r * O  of the goal: 0 <= xt_min c r * O and (W - 1 - 16 * G - xt_min c r) * O >= 0 (W, G from the hypothesis 16 * G + r < W) *)
Ltac minfg := repeat match goal with
  | |- context [xt_min ?c ?r * ?O] => is_var r;
      lazymatch goal with
      | _ : 0 <= xt_min c r * O |- _ => fail
      | _ => idtac
      end;
      match goal with
      | HRm : 16 * ?G + r < ?W |- _ =>
          pose proof (Z.mul_nonneg_nonneg (xt_min c r) O ltac:(pose proof (xt_min_spec c r); lia) ltac:(lia));
          pose proof (Z.mul_nonneg_nonneg (W - 1 - 16 * G - xt_min c r) O ltac:(pose proof (xt_min_spec c r); lia) ltac:(lia))
      end
  end.

(* the same for every xt_min term of the goal (second argument any term): used by the load merges, where the mins have the form xt_min r (bh - 1) *)
Ltac vc_mingA := repeat match goal with
  | |- context [xt_min ?a ?r] => let E := fresh "Hmin" in destruct (xt_min_spec a r) as [[? E] | [? E]]; rewrite E in *; clear E
  end.
