(* Equivalence unit of the x24 package: the SSSE3 kernel reads the over-read window nin16, the RVV target reads the prefix nin = (bh - 1) * is + 3 * bw. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoSpec Require Import Observation.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtOuter XtRvvStride.
From XtLibG8 Require Import XtX8Eq.
From XtLibG24 Require Import XtX24Geo.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt_nin_split_facts24 : forall bh is bw, 1 <= bh -> 0 <= is -> 1 <= bw ->
  0 <= xt_nin_rows bh is (3 * bw) /\ xt_nin_rows bh is (3 * bw) <= xt_nin_rows bh is (xt_last24 bw).
Proof.
  intros bh is bw Hbh His Hbw. unfold xt_nin_rows.
  pose proof (xt_last24_ge bw Hbw). pose proof (Z.mul_nonneg_nonneg (bh - 1) is ltac:(lia) His). lia.
Qed.

Lemma xt_result_prefix_related24 : forall IN OLD1 OLD2 bw bh is os, 1 <= bw -> 1 <= bh -> 0 <= is -> 0 <= os -> Zlength OLD1 = Zlength OLD2 ->
  xt_nin_rows bh is (3 * bw) <= Zlength IN ->
  outputs_related 3 bw bh os (xt_result 3 IN OLD1 bw bh is os) (xt_result 3 (sublist 0 (xt_nin_rows bh is (3 * bw)) IN) OLD2 bw bh is os).
Proof.
  intros. apply (xt_result_prefix_related 3 IN OLD1 OLD2 bw bh is os ltac:(lia)); assumption.
Qed.
