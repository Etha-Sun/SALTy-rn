(* Entailment helpers of the AVX unit, part 2: network unfolding, geometry facts, clean row offsets. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt_net0 : forall X0 X1 X2 X3, xt_net X0 X1 X2 X3 0 = x86_mm256_insertf128_pd (x86_mm256_unpacklo_pd X0 X1) (x86_mm256_castpd256_pd128 (x86_mm256_unpacklo_pd X2 X3)) 1.
Proof. reflexivity. Qed.
Lemma xt_net1 : forall X0 X1 X2 X3, xt_net X0 X1 X2 X3 1 = x86_mm256_insertf128_pd (x86_mm256_unpackhi_pd X0 X1) (x86_mm256_castpd256_pd128 (x86_mm256_unpackhi_pd X2 X3)) 1.
Proof. reflexivity. Qed.
Lemma xt_net2 : forall X0 X1 X2 X3, xt_net X0 X1 X2 X3 2 = x86_mm256_permute2f128_pd (x86_mm256_unpacklo_pd X0 X1) (x86_mm256_unpacklo_pd X2 X3) 49.
Proof. reflexivity. Qed.
Lemma xt_net3 : forall X0 X1 X2 X3, xt_net X0 X1 X2 X3 3 = x86_mm256_permute2f128_pd (x86_mm256_unpackhi_pd X0 X1) (x86_mm256_unpackhi_pd X2 X3) 49.
Proof. reflexivity. Qed.

(* the window of the store of column c (aliased to column 0 when c >= w) lies inside the output; tile of 4 columns *)
Lemma xt_al_bound4 : forall g w c BW OS, 0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= c < 4 -> 0 <= OS ->
  0 <= 4 * g * OS + xt_al c w OS /\ 4 * g * OS + xt_al c w OS <= (BW - 1) * OS.
Proof.
  intros g w c BW OS Hg Hb Hw Hc HOS.
  rewrite xt_al_mul.
  assert (Hm : 0 <= 4 * g + xt_al c w 1 <= BW - 1) by (unfold xt_al; destruct (Z.ltb c w) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
  assert (E3 : 4 * g * OS + xt_al c w 1 * OS = (4 * g + xt_al c w 1) * OS) by ring.
  rewrite E3. split; nia.
Qed.

Ltac bdfacts4 :=
  match goal with |- context [xt_nout 8 ?BW ?BH ?OS] =>
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] =>
  match goal with H : ?w = BW - 4 * G |- _ =>
    pose proof (xt_al_bound4 G w 0 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound4 G w 1 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound4 G w 2 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    pose proof (xt_al_bound4 G w 3 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
  end end end.

(* clean row offsets of the loop loads (the unit asserts 32 g + (BH - bh) IS + k IS) *)
Ltac avx_loop_offs :=
  match goal with |- context [32 * ?G + (?BH - ?b) * ?IS + 3 * ?IS] =>
  match goal with Hi : ?i = ?PI + 32 * G + (BH - b) * IS |- _ =>
    replace (i - PI) with (32 * G + (BH - b) * IS + 0 * IS) by lia;
    replace (i + IS - PI) with (32 * G + (BH - b) * IS + 1 * IS) by lia;
    replace (i + IS + IS - PI) with (32 * G + (BH - b) * IS + 2 * IS) by lia;
    replace (i + IS + IS + IS - PI) with (32 * G + (BH - b) * IS + 3 * IS) by lia
  end end.
