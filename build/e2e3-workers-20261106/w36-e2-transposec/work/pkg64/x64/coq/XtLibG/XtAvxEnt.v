(* Entailment helpers of the AVX unit: witnesses of the register existentials (read off the left-hand side). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From XtLibG Require Import XtI64Mask XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac exw8 v := match goal with |- context [UIntArray.full ?p 8 ?T] => let q := constr:(&( &( v ) ->ₛ "s")) in constr_eq p q; Exists T end.
Ltac exw4 v := match goal with |- context [UIntArray.full ?p 4 ?T] => let q := constr:(&( &( v ) ->ₛ "s")) in constr_eq p q; Exists T end.
Ltac exg4 := match goal with |- context [xt_part _ _ _ _ _ _ _ _ (4 * ?G) _] => Exists G end.

(* loop cuts: EX H2 H1 B3..B0 A3..A0 g *)
Ltac exloop :=
  exw4 "qcpv_h2"; exw4 "qcpv_h1";
  exw8 "v1_3"; exw8 "v1_2"; exw8 "v1_1"; exw8 "v1_0";
  exw8 "v2_3"; exw8 "v2_2"; exw8 "v2_1"; exw8 "v2_0"; exg4.

(* tail cuts: EX H4 H3 B3..B0 U A2 A1 A0 g *)
Ltac extail :=
  exw4 "qcpv_h4"; exw4 "qcpv_h3";
  exw8 "v1_3"; exw8 "v1_2"; exw8 "v1_1"; exw8 "v1_0";
  exw8 "v2_3"; exw8 "v2_2"; exw8 "v2_1"; exw8 "v2_0"; exg4.
