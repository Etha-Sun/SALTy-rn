(* Closers for the tail phases of the x16 SSE2 unit (T1, T2, M cuts and the stores of the three phases). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86 XtX86Net XtX86Col XtX86Col2 XtX86Col3 XtX86Col4 XtX86Col5 XtX86Bits XtX86Chain XtX86Chain2 XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
Local Open Scope Z_scope.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.

(* the three bits of the row counter as arithmetic facts *)
Ltac bitsf :=
  match goal with Hb : ?b < 8, Hp : 0 < ?b |- _ => pose proof (xt_bits b ltac:(lia) ltac:(lia)) end.

(* colok of the register after  v = unpackhi_epi64(v, v)  /  v = srli_epi64(v, 32) / unchanged *)
Ltac cl_okhi :=
  match goal with |- xt_colok ?IN ?IS ?jc ?ir ?n (x86_mm_unpackhi_epi64 ?R ?R) = 1 =>
    match goal with Hc : xt_colok IN IS jc ?ir0 ?n0 R = 1 |- _ =>
      replace ir with (ir0 + 4) by lia; replace n with (n0 - 4) by lia; apply xt_colok_hi; [ lia | exact Hc ]
    end end.
Ltac cl_oksr :=
  match goal with |- xt_colok ?IN ?IS ?jc ?ir ?n (x86_mm_srli_epi64 ?R 32) = 1 =>
    match goal with Hc : xt_colok IN IS jc ?ir0 ?n0 R = 1 |- _ =>
      replace ir with (ir0 + 2) by lia; replace n with (n0 - 2) by lia; apply xt_colok_srl; [ lia | exact Hc ]
    end end.
Ltac cl_oksame :=
  match goal with |- xt_colok ?IN ?IS ?jc ?ir ?n ?R = 1 =>
    match goal with Hc : xt_colok IN IS jc ?ir0 ?n0 R = 1 |- _ =>
      replace ir with ir0 by lia; replace n with n0 by lia; exact Hc
    end end.
