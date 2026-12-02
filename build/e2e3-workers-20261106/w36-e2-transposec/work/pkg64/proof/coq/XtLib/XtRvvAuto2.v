(* Second layer of tactics for the x16 RVV unit: pointer values, load bounds. Names (BH, bh, IS, g, OS, BW, vl, ...) are those of the
   generated verification conditions (annotations of dev/rvv16/gen_unit.py). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtOuter XtLib.XtPhase XtLib.XtStrip XtLib.XtRvvAuto.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt_ul_small : forall e, 0 <= e < 18446744073709551616 -> unsigned_last_nbits e 64 = e.
Proof. intros. unfold unsigned_last_nbits. change (2 ^ 64) with 18446744073709551616. apply Z.mod_small. lia. Qed.

