(* Shared tactics for the VCs of the x8c8 packer units. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic CNotation.
Require Import Logic.LogicGenerator.demo932.Interface.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwBlock PackwKern.
Local Open Scope Z_scope.
Local Open Scope sets.
Import Snaive_C_Rules64.
Local Open Scope sac.

(* sizeof of the scalar types occurring in the units *)
Ltac fixsz := try rewrite ?sizeof_uint, ?sizeof_char, ?sizeof_uchar, ?sizeof_uint64 in *.

(* K counters: kc = 8 * kgroups + r (r = kc & 7, kgroups = kc >> 3) as a linear fact *)
Ltac ksplit :=
  match goal with
  | Hr : ?r = Z.land ?kc 7, Hk : ?kg = Z.shiftr ?kc 3 |- _ =>
      let H := fresh "Ksp" in
      pose proof (kc_basic kc kg r ltac:(lia) Hr Hk) as H;
      try rewrite <- Hk; try rewrite <- Hr
  end.

(* C division [÷] (Z.quot) of non-negative operands by positive literals: convert to Z.div so that lia relates the two *)
Ltac quot2div := repeat match goal with
  | |- context [Z.quot ?a ?b] => rewrite (Z.quot_div_nonneg a b ltac:(lia) ltac:(lia))
  | H : context [Z.quot ?a ?b] |- _ => rewrite (Z.quot_div_nonneg a b ltac:(lia) ltac:(lia)) in H
  | |- context [Z.rem ?a ?b] => rewrite (Z.rem_mod_nonneg a b ltac:(lia) ltac:(lia))
  | H : context [Z.rem ?a ?b] |- _ => rewrite (Z.rem_mod_nonneg a b ltac:(lia) ltac:(lia)) in H
  end.

(* rewrite the goal's [unsigned_last_nbits x n] with the hypotheses [unsigned_last_nbits x n = x] *)
Ltac rwnb := repeat match goal with H : unsigned_last_nbits ?x ?n = ?x |- context [unsigned_last_nbits ?x ?n] => rewrite H end.

(* NC-remainder pointer clamps: [zmin i (n-1)] is determined by the case of [n] *)
Ltac minsplit := repeat first [ rewrite Z.min_l in * by lia | rewrite Z.min_r in * by lia ].
Ltac ptrclamp := intros; fixsz; unfold zmin in *; minsplit; entailer!; try nia.

(* the opaque assertion names are plain array assertions *)
Ltac unfold_names := try unfold hdr_out, hdr_slot, hdr_keep, hdr_done, out_done, out_rest, out_pfx, tail_out, kout, out_buf in *.

(* kernel loop-body VCs: unpack [bnd_ok], name the block coordinates *)
Ltac kpre :=
  fixsz; kbound; quot2div; unfold ofs2, ofs3 in *;
  match goal with H : bnd_ok _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    let Hb := fresh "Hbnd" in pose proof H as Hb; unfold bnd_ok in Hb;
    destruct Hb as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT) end;
  match goal with H : (?a - ?m) mod 8 = 0 |- _ =>
    assert (Hnb : a - m = 8 * ((a - m) / 8)) by (clear - H; pose proof (Z.div_mod (a - m) 8 ltac:(lia)); lia);
    set (nb := (a - m) / 8) in * end;
  match goal with H : ?w = ?wb + (?gp - ?g) * ?nc * ?kc |- _ => set (gg := gp - g) in * end.

(* finish an entailment whose right side is [“p1” && ... && spatial] with the spatial part already in place *)
Ltac fin_sp := repeat (apply coq_prop_andp_right; [ | first [ assumption | lia ] ]); try first [ exact (derivable1_refl _) | (eapply derivable1_trans; [ apply sep_swap | exact (derivable1_refl _) ]) | (eapply derivable1_trans; [ apply sep_perm4 | exact (derivable1_refl _) ]) | (eapply derivable1_trans; [ apply perm_a | exact (derivable1_refl _) ]) | (eapply derivable1_trans; [ apply assoc4 | exact (derivable1_refl _) ]) ].

(* kernel block facts: names of the context variables are passed in *)
Ltac kblk nc kc ex NB BLK NT gp :=
  match goal with
  | HNBe : NB = (nc + 7) / 8, HBLKe : BLK = 32 + 64 * ((kc + 7) / 8) + ex,
    HNTe : NT = gp * ((nc + 7) / 8) * (32 + 64 * ((kc + 7) / 8) + ex) - ex |- _ =>
      assert (Hg1 : 1 <= gp) by lia;
      assert (Hnc1 : 1 <= nc) by lia;
      assert (Hkc1 : 1 <= kc) by lia;
      assert (HNB : NB = nblk nc) by (unfold nblk; exact HNBe);
      assert (HBLK : BLK = blk kc ex) by (unfold blk, pay, kbc; exact HBLKe);
      assert (HPAY : 32 + 64 * ((kc + 7) / 8) = pay kc) by (unfold pay, kbc; reflexivity);
      assert (HNT2 : NT = total gp nc kc ex);
      [ unfold total; rewrite <- HNB, <- HBLK; rewrite HNTe; rewrite HNB, HBLK; unfold nblk, blk, pay, kbc; reflexivity | ]
  end.

(* second half of the block facts (after [kblk]): block (gg, nb) lies inside the output *)
Ltac kblk2 nc kc ex NB BLK NT gp gg nb :=
  assert (Hnbr : 0 <= nb < nblk nc);
  [ unfold nblk; split;
    [ subst nb; apply Z.div_pos; lia
    | assert (nb + 1 <= (nc + 7) / 8) by (apply Z.div_le_lower_bound; lia); lia ] | ];
  assert (Hggr : 0 <= gg < gp) by (subst gg; lia);
  pose proof (blk_total gp nc kc ex ltac:(lia) ltac:(lia) ltac:(lia) gg nb ltac:(assumption) ltac:(assumption)) as Hbt;
  match goal with
  | H1 : NB = nblk nc, H2 : BLK = blk kc ex, H3 : NT = total gp nc kc ex |- _ => rewrite <- H1, <- H2, <- H3 in Hbt
  end;
  pose proof (PAY_ge 0 kc 0 ltac:(lia)) as Hpg;
  match goal with H1 : NB = nblk nc |- _ =>
    assert (HNBp : 1 <= NB) by (rewrite H1; unfold nblk; apply Z.div_le_lower_bound; lia) end;
  assert (HD0 : 0 <= (gg * NB + nb) * BLK);
  [ apply Z.mul_nonneg_nonneg; [ | lia ];
    apply Z.add_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | subst nb; apply Z.div_pos; lia ] | ].

(* split the pure conjuncts of a kernel VC and close the usual ones *)
Ltac kfin NB nc BLK kc ex :=
  split_pure;
  try first [ assumption
            | (match goal with H1 : NB = (nc + 7) / 8, H2 : BLK = 32 + 64 * ((kc + 7) / 8) + ex |- _ => rewrite <- H1, <- H2; lia end)
            | (right; split; [ reflexivity | lia ]) ].

(* unpack [bnd_ok] into named facts *)
Ltac bndf :=
  match goal with H : bnd_ok _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
    let Hb := fresh "Hbnd" in pose proof H as Hb; unfold bnd_ok in Hb;
    destruct Hb as (Hwb & Hob & Hbb & Hg0 & Hnc0 & Hkc0 & Hex0 & HX & HBl & HO0 & Hw & Ho & Hbi & HNT) end.
