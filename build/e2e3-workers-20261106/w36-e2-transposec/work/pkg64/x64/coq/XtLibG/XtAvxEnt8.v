(* Entailment helpers of the AVX unit, part 8: outer loop back-edge. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop XtAvxEnt4.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac exg4p := match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] => Exists (G + 1) end.

Ltac avx_adv :=
  match goal with |- UCharArray.full ?p ?n (xt_part 8 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?g) ?BH) |-- UCharArray.full ?p ?n (xt_part 8 4 _ _ _ _ _ _ (4 * (?g + 1)) 0) =>
    rewrite (xt_part_adv 8 4 IN OLD BW BH IS OS (4 * g) ltac:(lia) ltac:(lia) ltac:(lia));
    replace (4 * g + 4) with (4 * (g + 1)) by lia; apply derivable1_refl
  end.
