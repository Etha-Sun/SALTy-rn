(* Proof-search tactics for the verification conditions of the x16 RVV unit. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtOuter XtLib.XtPhase XtLib.XtStrip.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Ltac vct := intros; entailer!.

Ltac vc_so :=
  repeat match goal with
  | H : xt_strideok ?E ?w ?h ?s = 1 |- _ => apply (proj1 (xt_strideok_iff E w h s)) in H
  end.
Ltac vc_sz := try (rewrite ?sizeof_ushort, ?sizeof_uchar, ?sizeof_uint in * ).
Ltac vc_ul := unfold unsigned_last_nbits in *; change (2 ^ 64) with 18446744073709551616 in *.

(* the products of the geometry are non-negative: (BW-1)*OS, (BH-1)*IS *)
Ltac vc_geomfacts :=
  unfold xt_nout, xt_nin_rows, xt_last16 in *;
  repeat match goal with
  | H : context [(?a - 1) * ?s] |- _ =>
      lazymatch goal with
      | H0 : 0 <= (a - 1) * s |- _ => fail
      | _ => let E := fresh "Hgm" in
             assert (E : 0 <= (a - 1) * s) by (apply Z.mul_nonneg_nonneg; lia)
      end
  end.

Ltac vc_modsmall :=
  repeat match goal with
  | H : context [?e mod 18446744073709551616] |- _ =>
      let Hb := fresh "Hb" in
      assert (Hb : 0 <= e < 18446744073709551616) by (first [ lia | nia ]);
      rewrite (Z.mod_small e Hb) in H;
      clear Hb
  end.

Ltac vc_false := intros; vc_so; vc_sz; vc_geomfacts; vc_ul; vc_modsmall; first [ lia | nia ].
