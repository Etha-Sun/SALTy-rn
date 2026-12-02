(* The invariant facts of the x8 unit packed into two Z-valued predicates (QCP's entailer is quadratic in the number of pure conjuncts: one conjunct each
   instead of ~30).  xt8_fp: the input domain; xt8_fr: the bindings of the function's constants.  Elimination lemmas give the conjunctions back. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Psatz Coq.Bool.Bool.
From SimpleC.SL Require Export Mem SeparationLogic.
From XtLib Require Import XtBaseE XtDefs XtX86.
Local Open Scope Z_scope.

Definition W64 : Z := 18446744073709551615.

Definition xt8_fpP (BW BH IS OS PI PO : Z) (IN OLD : list Z) : Prop :=
  1 <= BW /\ 1 <= BH /\ xt_strideok 1 BW BH OS = 1 /\ xt_strideok 1 BH BW IS = 1 /\ 0 <= IS /\ IS <= W64 /\ 0 <= OS /\ OS <= W64 /\
  0 <= PI /\ PI + xt_nin_rows BH IS (xt_last16 1 BW) <= W64 /\ xt_nin_rows BH IS (xt_last16 1 BW) <= 9223372036854775807 /\
  0 <= PO /\ PO + xt_nout 1 BW BH OS <= W64 /\ Zlength IN = xt_nin_rows BH IS (xt_last16 1 BW) /\ Zlength OLD = xt_nout 1 BW BH OS /\ xt_bytes IN = 1.

Definition xt8_fp (BW BH IS OS PI PO : Z) (IN OLD : list Z) : Z :=
  if (1 <=? BW) && (1 <=? BH) && (xt_strideok 1 BW BH OS =? 1) && (xt_strideok 1 BH BW IS =? 1) && (0 <=? IS) && (IS <=? W64) && (0 <=? OS) && (OS <=? W64) &&
     (0 <=? PI) && (PI + xt_nin_rows BH IS (xt_last16 1 BW) <=? W64) && (xt_nin_rows BH IS (xt_last16 1 BW) <=? 9223372036854775807) &&
     (0 <=? PO) && (PO + xt_nout 1 BW BH OS <=? W64) && (Zlength IN =? xt_nin_rows BH IS (xt_last16 1 BW)) && (Zlength OLD =? xt_nout 1 BW BH OS) && (xt_bytes IN =? 1)
  then 1 else 0.

Lemma xt8_fp_elim : forall BW BH IS OS PI PO IN OLD, xt8_fp BW BH IS OS PI PO IN OLD = 1 -> xt8_fpP BW BH IS OS PI PO IN OLD.
Proof.
  intros. unfold xt8_fp in H. unfold xt8_fpP.
  destruct ((1 <=? BW) && (1 <=? BH) && (xt_strideok 1 BW BH OS =? 1) && (xt_strideok 1 BH BW IS =? 1) && (0 <=? IS) && (IS <=? W64) && (0 <=? OS) && (OS <=? W64) &&
     (0 <=? PI) && (PI + xt_nin_rows BH IS (xt_last16 1 BW) <=? W64) && (xt_nin_rows BH IS (xt_last16 1 BW) <=? 9223372036854775807) &&
     (0 <=? PO) && (PO + xt_nout 1 BW BH OS <=? W64) && (Zlength IN =? xt_nin_rows BH IS (xt_last16 1 BW)) && (Zlength OLD =? xt_nout 1 BW BH OS) && (xt_bytes IN =? 1)) eqn:E;
    [ | discriminate ].
  rewrite !andb_true_iff in E. rewrite !Z.leb_le, !Z.eqb_eq in E. lia.
Qed.

Lemma xt8_fp_intro : forall BW BH IS OS PI PO IN OLD, xt8_fpP BW BH IS OS PI PO IN OLD -> xt8_fp BW BH IS OS PI PO IN OLD = 1.
Proof.
  intros. unfold xt8_fpP in H. unfold xt8_fp.
  assert (E : ((1 <=? BW) && (1 <=? BH) && (xt_strideok 1 BW BH OS =? 1) && (xt_strideok 1 BH BW IS =? 1) && (0 <=? IS) && (IS <=? W64) && (0 <=? OS) && (OS <=? W64) &&
     (0 <=? PI) && (PI + xt_nin_rows BH IS (xt_last16 1 BW) <=? W64) && (xt_nin_rows BH IS (xt_last16 1 BW) <=? 9223372036854775807) &&
     (0 <=? PO) && (PO + xt_nout 1 BW BH OS <=? W64) && (Zlength IN =? xt_nin_rows BH IS (xt_last16 1 BW)) && (Zlength OLD =? xt_nout 1 BW BH OS) && (xt_bytes IN =? 1)) = true).
  { rewrite !andb_true_iff. rewrite !Z.leb_le, !Z.eqb_eq. lia. }
  rewrite E. reflexivity.
Qed.

Definition xt8_frP (input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH : Z) : Prop :=
  input = PI /\ output = PO /\ ist = IS /\ ost = OS /\ bh = BH /\ th = 16 /\ tw = 16 /\ thb = 16 /\ twb = 16 /\
  ires = unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64 /\ ores = unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64 /\ mos = unsigned_last_nbits (- OS) 64.

Definition xt8_fr (input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH : Z) : Z :=
  if (input =? PI) && (output =? PO) && (ist =? IS) && (ost =? OS) && (bh =? BH) && (th =? 16) && (tw =? 16) && (thb =? 16) && (twb =? 16) &&
     (ires =? unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64) && (ores =? unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64) && (mos =? unsigned_last_nbits (- OS) 64)
  then 1 else 0.

Lemma xt8_fr_elim : forall input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH,
  xt8_fr input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH = 1 -> xt8_frP input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH.
Proof.
  intros. unfold xt8_fr in H. unfold xt8_frP.
  destruct ((input =? PI) && (output =? PO) && (ist =? IS) && (ost =? OS) && (bh =? BH) && (th =? 16) && (tw =? 16) && (thb =? 16) && (twb =? 16) &&
     (ires =? unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64) && (ores =? unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64) && (mos =? unsigned_last_nbits (- OS) 64)) eqn:E;
    [ | discriminate ].
  rewrite !andb_true_iff in E. rewrite !Z.eqb_eq in E. tauto.
Qed.

Lemma xt8_fr_intro : forall input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH,
  xt8_frP input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH -> xt8_fr input output ist ost bh th tw thb twb ires ores mos PI PO IS OS BH = 1.
Proof.
  intros. unfold xt8_frP in H. unfold xt8_fr.
  assert (E : ((input =? PI) && (output =? PO) && (ist =? IS) && (ost =? OS) && (bh =? BH) && (th =? 16) && (tw =? 16) && (thb =? 16) && (twb =? 16) &&
     (ires =? unsigned_last_nbits (16 - xt_rd BH 16 * IS) 64) && (ores =? unsigned_last_nbits (16 * OS - xt_rd BH 2 - 16) 64) && (mos =? unsigned_last_nbits (- OS) 64)) = true).
  { rewrite !andb_true_iff. rewrite !Z.eqb_eq. tauto. }
  rewrite E. reflexivity.
Qed.

(* unpack both facts of the context (the packed hypotheses stay, tagged, so that a goal asking for them is closed by assumption) *)
Definition xt8_tag (P : Prop) : Prop := P.
Ltac x8_unp :=
  repeat match goal with
  | H : xt8_fp ?a ?b ?c ?d ?e ?f ?g ?h = 1 |- _ =>
      let HP := fresh "HfpP" in pose proof (xt8_fp_elim _ _ _ _ _ _ _ _ H) as HP; change (xt8_fp a b c d e f g h = 1) with (xt8_tag (xt8_fp a b c d e f g h = 1)) in H;
      unfold xt8_fpP, W64 in HP; destruct HP as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?)
  | H : xt8_fr ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n ?o ?pp ?q = 1 |- _ =>
      let HP := fresh "HfrP" in pose proof (xt8_fr_elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HP; change (xt8_fr a b c d e f g h i j k l m n o pp q = 1) with (xt8_tag (xt8_fr a b c d e f g h i j k l m n o pp q = 1)) in H;
      unfold xt8_frP in HP; destruct HP as (?&?&?&?&?&?&?&?&?&?&?&?)
  end.
