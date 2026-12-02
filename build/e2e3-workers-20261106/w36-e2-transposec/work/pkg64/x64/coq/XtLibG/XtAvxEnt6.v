(* Entailment helpers of the AVX unit, part 6: tail register witnesses and xt_lo. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop XtAvxEnt4 XtAvxEnt5.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt_lo0 : forall X, xt_lo X 0 = x86_mm256_castpd256_pd128 X.
Proof. reflexivity. Qed.
Lemma xt_lo1 : forall X, xt_lo X 1 = x86_mm256_extractf128_pd X 1.
Proof. reflexivity. Qed.

(* tail cuts T0 and the blocks: EX H4 H3 B3..B0 A2 A1 A0 U0 g *)
Ltac extail2 :=
  exw4 "qcpv_h4"; exw4 "qcpv_h3";
  exw8 "v1_3"; exw8 "v1_2"; exw8 "v1_1"; exw8 "v1_0";
  exw8 "v2_2"; exw8 "v2_1"; exw8 "v2_0"; exw8 "v2_3"; exg4.
