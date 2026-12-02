(* Entailment helpers of the AVX unit, part 7: collapse of the tail stores. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtRvvUl XtLib.XtRvvAlt
  XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3 XtLib.XtX86 XtLib.XtX86Chain XtLib.XtX86Net XtLib.XtX86Aux.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtI64Mask XtAvx XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop XtAvxEnt4 XtAvxEnt5 XtAvxTail.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* the offsets of the loads inside the stored lanes *)
Ltac avx_tc_offs n :=
  intros j Hj;
  first [ (assert (j = 0) as -> by lia; cbn;
           match goal with Hbb : ?b < 4 |- _ => first [ (assert (Hb3 : b = 3) by lia; subst b) | (assert (Hb2 : b = 2) by lia; subst b) | (assert (Hb1 : b = 1) by lia; subst b) | idtac ] | _ => idtac end;
           vc_minid; lia)
        | (assert (j = 0 \/ j = 1) as [-> | ->] by lia; cbn; vc_minid; lia)
        | (match goal with |- ?G => idtac "OFFS FAIL" G end; fail) ].

Ltac avx_tc n b :=
  match goal with |- UCharArray.full ?p ?nn (xt_put _ (4 * ?g * ?OS + xt_al 0 ?w ?OS + 8 * ?irow) (x86_store_bytes_u ?S _)) |-- UCharArray.full ?p ?nn (xt_part 8 4 ?IN ?OLD ?BW ?BH ?IS ?OS (4 * ?g) ?IR2) =>
  match S with
  | x86_mm256_castpd256_pd128 (x86_mm256_insertf128_pd (x86_mm256_unpacklo_pd (x86_mm256_maskload_pd_b ?M ?IN ?o0) (x86_mm256_maskload_pd_b ?M ?IN ?o1))
                              (x86_mm256_castpd256_pd128 (x86_mm256_unpacklo_pd (x86_mm256_maskload_pd_b ?M ?IN ?o2) ?U)) 1) =>
    let Hc := fresh "Hc" in assert (Hc : xt_part 8 4 IN OLD BW BH IS OS (4 * g) IR2 = xt_part 8 4 IN OLD BW BH IS OS (4 * g) (irow + n)) by (f_equal; lia); rewrite Hc;
    rewrite <- (xt_tail_chain IN OLD BW BH IS OS g w irow n b M U o0 o1 o2
                  ltac:(first [ assumption | (apply (proj1 (xt_strideok_iff _ _ _ _)); assumption) ]) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(avx_mon)
                  ltac:(avx_tc_offs n));
    apply derivable1_refl
  | x86_mm256_extractf128_pd (x86_mm256_insertf128_pd (x86_mm256_unpacklo_pd (x86_mm256_maskload_pd_b ?M ?IN ?o0) (x86_mm256_maskload_pd_b ?M ?IN ?o1))
                              (x86_mm256_castpd256_pd128 (x86_mm256_unpacklo_pd (x86_mm256_maskload_pd_b ?M ?IN ?o2) ?U)) 1) 1 =>
    let Hc := fresh "Hc" in assert (Hc : xt_part 8 4 IN OLD BW BH IS OS (4 * g) IR2 = xt_part 8 4 IN OLD BW BH IS OS (4 * g) (irow + n)) by (f_equal; lia); rewrite Hc;
    rewrite <- (xt_tail_chain IN OLD BW BH IS OS g w irow n b M U o0 o1 o2
                  ltac:(first [ assumption | (apply (proj1 (xt_strideok_iff _ _ _ _)); assumption) ]) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(avx_mon)
                  ltac:(avx_tc_offs n));
    apply derivable1_refl
  end end.
