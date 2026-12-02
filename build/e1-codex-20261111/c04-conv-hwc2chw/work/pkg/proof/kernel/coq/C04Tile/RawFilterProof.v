(* Filter skipped right taps before reducing the public left fold. *)
From Coq Require Import ZArith List Bool Lia Logic.FunctionalExtensionality.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Actual Require Import PixelRaw.
Local Open Scope Z_scope.
Lemma fold_left_filter_skip : forall (A B:Type) (skip:B->bool) (f:A->B->A) l a,
 fold_left (fun acc t=>if skip t then acc else f acc t) l a=
 fold_left f (filter (fun t=>negb(skip t)) l) a.
Proof.
 intros A B skip f l;induction l as [|t l IH];intros a;[reflexivity|].
 cbn [fold_left filter];destruct (skip t);cbn [negb];apply IH.
Qed.
Definition right_taps n x :=filter (fun t:Tap=>let '(dx,ci,ky):=t in negb(n<=?2*x+dx-1)) order_A.
Lemma raw_A_filter : forall F input zero weights h n top y x block ln,
 raw_A F input zero weights h n top y x block ln=
 fold_left (full_step_A F input zero weights h n top y x block ln) (right_taps n x)
 (bits32(get F (weights+4*(112*block+ln)))).
Proof.
 intros;unfold raw_A,right_taps.
 assert (Hpred:(fun t:Tap=>let '(dx,ci,ky):=t in negb(n<=?2*x+dx-1))=(fun t:Tap=>negb(let '(dx,ci,ky):=t in n<=?2*x+dx-1))).
 { apply functional_extensionality;intros [[dx ci] ky];reflexivity. }
 rewrite Hpred.

 transitivity (fold_left (fun acc t=>if (let '(dx,ci,ky):=t in n<=?2*x+dx-1) then acc else full_step_A F input zero weights h n top y x block ln acc t) order_A (bits32(get F (weights+4*(112*block+ln))))).
 - apply fold_left_ext_member;intros [[dx ci] ky] HT acc;reflexivity.
 - apply fold_left_filter_skip.
Qed.
Print Assumptions fold_left_filter_skip.
Print Assumptions raw_A_filter.
Lemma right_taps_last : forall n x,2*x+1=n ->right_taps n x=firstn 18 order_A.
Proof.
 intros n x HN;unfold right_taps.
 change (filter (fun t:Tap=>let '(dx,ci,ky):=t in negb(n<=?2*x+dx-1)) order_A=
 filter (fun t:Tap=>let '(dx,ci,ky):=t in dx<?2) order_A).
 apply filter_ext_in;intros t HT.
 unfold order_A in HT;cbn [flat_map map seq] in HT.
 repeat destruct HT as [HT|HT];try contradiction;subst t;
 match goal with |- negb(Z.leb n ?col) = ?b =>destruct (Z.leb_spec n col);cbn [negb];first[reflexivity|lia] end.
Qed.
Lemma lastwindow_raw : forall F input zero weights h n top y x block ln,
 2*x+1=n ->raw_A F input zero weights h n top y x block ln=
 fold_left (full_step_A F input zero weights h n top y x block ln) (firstn 18 order_A)
 (bits32(get F (weights+4*(112*block+ln)))).
Proof. intros;rewrite raw_A_filter,right_taps_last by assumption;reflexivity. Qed.
Print Assumptions right_taps_last.
Print Assumptions lastwindow_raw.
