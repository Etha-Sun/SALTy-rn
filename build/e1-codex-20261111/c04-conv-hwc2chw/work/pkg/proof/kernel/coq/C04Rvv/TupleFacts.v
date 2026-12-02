(* Active tuple components of the pinned six-way segment-load model. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model Memory.
From C04Actual Require Import SnapshotFacts.
From C04Rvv Require Import ActiveFacts.
Local Open Scope Z_scope.
Lemma segment_active : forall vmax vl vals tails k,
 0<=vl<=vmax ->Zlength tails=6*(vmax-vl) ->0<=k<6 ->
 active_eq vl (rv_vget_list vmax k (rv_vlseg6_list vmax vl vals tails))
 (fun j=>bits32(Znth(6*j+k)vals(of32 0))).
Proof.
 intros vmax vl vals tails k HV HT HK j HJ.
 unfold rv_vget_list;rewrite Znth_sublist by nia.
 unfold rv_vlseg6_list.
 assert(HKcases:k=0\/k=1\/k=2\/k=3\/k=4\/k=5) by lia.
 destruct HKcases as [HK0 | [HK0 | [HK0 | [HK0 | [HK0 | HK0]]]]];subst k;
 repeat first[
   rewrite NeonLibFacts.Znth_app_l by(rewrite ?Zlength_vlseg6_comp,?Zlength_sublist_Z by lia;lia)
 | rewrite NeonLibFacts.Znth_app_r by(rewrite ?Zlength_vlseg6_comp,?Zlength_sublist_Z by lia;lia)];
 unfold rv_vlseg6_comp;
 repeat rewrite Zlength_vgen by lia;
 repeat rewrite Zlength_sublist_Z by lia;
 replace (j+0*vmax) with j by ring;
 repeat match goal with |-context[Znth ?idx (vgen vl _) 0]=>
   replace idx with j by ring end;
 match goal with |-context[vgen vl ?f]=>change(vgen vl f)with(ngen vl f) end;
 rewrite Znth_ngen by lia;reflexivity.
Qed.
Print Assumptions segment_active.
