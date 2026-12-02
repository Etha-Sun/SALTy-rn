(* Entailment helpers of the AVX unit, part 5: tail row offsets (the unit asserts 32 g + (BH - bh) IS + xt_min r (bh - 1) IS). *)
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

(* i - PI = 32 g + (BH - bh) IS (+ xt_min r (bh - 1) IS) for the row pointers i0, i1, i2 of the tail *)
Ltac avx_t0off :=
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) (?BH - ?b)] =>
  match goal with |- context [UCharArray.full ?PI (xt_nin_rows BH ?IS _) _] =>
  match goal with Hi : ?i = unsigned_last_nbits (PI + 32 * G + (BH - b) * IS) 64 |- _ =>
    let E := fresh "Eo" in
    assert (E : i - PI = 32 * G + (BH - b) * IS) by (rewrite Hi; rewrite xt_ul_small by (split; unfold xt_nin_rows in *; lia); lia);
    rewrite E in *
  end end end.

Ltac avx_t1off r :=
  match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) (?BH - ?b)] =>
  match goal with |- context [UCharArray.full ?PI (xt_nin_rows BH ?IS _) _] =>
  match goal with Hi : ?i = unsigned_last_nbits (PI + 32 * G + (BH - b) * IS + xt_min r (b - 1) * IS) 64 |- _ =>
    let E := fresh "Eo" in
    assert (E : i - PI = 32 * G + (BH - b) * IS + xt_min r (b - 1) * IS) by (rewrite Hi; rewrite xt_ul_small by (split; unfold xt_nin_rows in *; lia); lia);
    rewrite E in *
  end end end.
