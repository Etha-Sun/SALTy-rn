(* Entailment helpers of the AVX unit, part 4: loop-back (row Inv) and the strip chain. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* witnesses of the local variables of the outer invariant, which the row invariant keeps as stale existentials *)
Ltac exlb :=
  match goal with |- context [UCharArray.full ?PI (xt_nin_rows ?BH ?IS (8 * ?BW)) _] =>
  match goal with |- context [UCharArray.full ?PO (xt_nout 8 BW BH ?OS) _] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] =>
  match goal with Hw : ?w = BW - 4 * G |- _ =>
  match goal with Hor : ?orst = unsigned_last_nbits (4 * OS - xt_rd BH 2 * 8) 64 |- _ =>
  match goal with Hir : ?irst = unsigned_last_nbits (32 - xt_rd BH 4 * IS) 64 |- _ =>
  match goal with H32 : ?t32 = 32 |- _ =>
  match goal with H4 : ?t4 = 4 |- _ =>
    Exists G;
    Exists (xt_min (BW - 4 * G - 1) 3);
    Exists (unsigned_last_nbits (PO + 4 * G * OS + xt_al 3 w OS) 64 + 0);
    Exists (unsigned_last_nbits (PO + 4 * G * OS + xt_al 2 w OS) 64 + 0);
    Exists (unsigned_last_nbits (PO + 4 * G * OS + xt_al 1 w OS) 64 + 0);
    Exists (unsigned_last_nbits (PO + 4 * G * OS) 64);
    Exists (unsigned_last_nbits (PI + 32 * G) 64);
    Exists w; Exists G; Exists orst; Exists irst; Exists t32; Exists t32; Exists t4; Exists t4
  end end end end end end end end.

(* mask lanes: a column c < w is active (rem = min (BW - 4 g - 1) 3) *)
Ltac avx_mon :=
  intros; match goal with |- xt_mon ?M ?c = true => match goal with H : ?r = xt_min _ 3 |- _ =>
    first [ (change (xt_mon (xt_MK r) c = true); rewrite xt_mon_MK by (vc_min; lia); apply Z.leb_le; vc_min; lia) ] end end.

(* the four stores of a strip of the row loop collapse into xt_part advanced by four rows *)
Ltac avx_loop_chain :=
  match goal with |- UCharArray.full ?p ?nn (xt_put _ (4 * ?g * ?OS + xt_al 0 ?w ?OS + 8 * ?irow) _) |-- UCharArray.full ?p ?nn (xt_part 8 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?g) ?IR2) =>
  match goal with |- context [x86_mm256_maskload_pd_b ?M ?IN _] =>
    let Hc := fresh "Hc" in assert (Hc : IR2 = irow + 4) by lia; rewrite Hc;
    rewrite <- (xt_loop_chain IN OLD BW BH IS OS g w irow M
                  ltac:(first [ assumption | (apply (proj1 (xt_strideok_iff _ _ _ _)); assumption) ]) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(avx_mon));
    apply derivable1_refl
  end end.

Lemma xt_rem4_step : forall a, 0 <= a -> Z.rem a 4 = 0 -> Z.rem (a + 4) 4 = 0.
Proof.
  intros a Ha H. rewrite Z.rem_mod_nonneg in * by lia.
  replace (a + 4) with (a + 1 * 4) by lia. rewrite Z.mod_add by lia. exact H.
Qed.

Lemma xt_masktab_valid2 : forall x, Int64Array.full x 7 xt_masktab |-- “ 0 <= x /\ x + 55 <= 18446744073709551615 ”.
Proof.
  intros x. prop_apply (xt_masktab_valid x). Intros.
  entailer!; unfold addr_max_unsigned in *; cbn in *; split; lia.
Qed.
