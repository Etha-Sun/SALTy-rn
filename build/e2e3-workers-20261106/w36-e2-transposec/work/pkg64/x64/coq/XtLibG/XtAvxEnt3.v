(* Entailment helpers of the AVX unit, part 3: joins of the stored windows. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt XtAvxEnt2.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* join the stored window back, dropping an empty undef frame first *)
Ltac avx_join2 :=
  match goal with |- UCharArray.full ?o ?m ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) =>
    eapply derivable1_trans; [ | apply (xt_join3b p n S a m V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(avx_zl) ltac:(rewrite ?Zlength_x86_store_bytes_u; lia)) ];
    try (match goal with |- context [UCharArray.undef_full ?x (?k - ?k)] => replace (k - k) with 0 by lia; rewrite (UCharArray.undef_full_empty x) end);
    entailer_with ltac:(lia)
  end.
