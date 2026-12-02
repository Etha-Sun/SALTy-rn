(* Proof-search helpers of the AVX unit (ported from XtLib/XtX86Aux.v for E = 8, tile 4 x 4). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From XtLibG Require Import XtI64Mask XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac vc_sz ::= try (rewrite ?sizeof_ushort, ?sizeof_uchar, ?sizeof_uint, ?sizeof_double, ?sizeof_int64 in * ).

Ltac avx_zl := repeat (rewrite Zlength_xt_put || rewrite Zlength_xt_part); lia.

(* carve the undef window of one store out of the output array *)
Ltac avx_carve :=
  match goal with |- UCharArray.full ?p ?n ?S |-- UCharArray.full _ ?a _ ** (UCharArray.undef_full ?o ?m ** _) =>
    let Ho := fresh "Ho" in assert (Ho : o = p + a) by lia; rewrite Ho;
    apply (xt_split3r p n S a m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(avx_zl))
  end.

(* join the stored window back *)
Ltac avx_join :=
  match goal with |- UCharArray.full ?o ?m ?V ** _ |-- UCharArray.full ?p ?n (xt_put ?S ?a ?V) =>
    apply (xt_join3b p n S a m V o ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(avx_zl) ltac:(rewrite ?Zlength_x86_store_bytes_u; lia))
  end.
