(* Functional recipe only. Source-body refinement and callers are separate debt. *)
From Coq Require Import ZArith List Bool Lia.
Require Import VektoRvv.RvvModel NeonLib.NeonLib IntegerBridge PipelineBridge Observation.
Module R := VektoRvv.RvvModel.
Module N := NeonLib.NeonLib.
Import ListNotations.
Local Open Scope Z_scope.
Lemma rvv_fold_range : forall xs acc,
 0<=acc<4294967296 ->0<=rvv_fold acc xs<4294967296.
Proof.
 induction xs as [|[b a] xs IH];intros acc H;[exact H|].
 cbn [rvv_fold];apply IH;apply widening_range.
Qed.
Lemma neon_fold_chunks : forall xs ys acc,
 neon_fold acc (xs++ys)=neon_fold (neon_fold acc xs) ys.
Proof. induction xs as [|[b a] xs IH];intros;cbn;[reflexivity|apply IH]. Qed.
Lemma rvv_fold_chunks : forall xs ys acc,
 rvv_fold acc (xs++ys)=rvv_fold (rvv_fold acc xs) ys.
Proof. induction xs as [|[b a] xs IH];intros;cbn;[reflexivity|apply IH]. Qed.
Theorem arbitrary_chunk_schedules : forall chunks acc,
 List.fold_left (fun a xs=>neon_fold a xs) chunks acc=neon_fold acc (List.concat chunks) /\
 List.fold_left (fun a xs=>rvv_fold a xs) chunks acc=rvv_fold acc (List.concat chunks).
Proof.
 induction chunks as [|xs chunks IH];intros acc;[split;reflexivity|].
 cbn [List.fold_left List.concat]. rewrite neon_fold_chunks,rvv_fold_chunks.
 split;apply IH.
Qed.
Record lane_work := {
 initial_acc:Z;
 products:list (Z*Z);
 inv_bits:Z;
 scale_bits:Z;
 bias_bits:Z;
 lower_bits:Z;
 upper_bits:Z
}.
Definition work_wf w :=
 0<=initial_acc w<4294967296 /\ byte_terms (products w) /\
 0<=inv_bits w<4294967296 /\ 0<=scale_bits w<4294967296 /\
 0<=bias_bits w<4294967296 /\ 0<=lower_bits w<4294967296 /\ 0<=upper_bits w<4294967296.
Definition neon_lane ms fs w := neon_pipeline ms fs
 (neon_fold (initial_acc w) (products w))
 (inv_bits w) (scale_bits w) (bias_bits w) (lower_bits w) (upper_bits w).
Definition rvv_lane w := rvv_pipeline
 (rvv_fold (initial_acc w) (products w))
 (inv_bits w) (scale_bits w) (bias_bits w) (lower_bits w) (upper_bits w).
Theorem lane_recipe_equivalent : forall ms fs w,work_wf w ->lane_related (neon_lane ms fs w) (rvv_lane w).
Proof.
 intros ms fs w [Ha [Ht [Hi [Hs [Hb [Hl Hh]]]]]].
 unfold neon_lane,rvv_lane. rewrite integer_folds_agree by assumption.
 apply floating_pipeline_bridge;try assumption;apply rvv_fold_range;assumption.
Qed.
Definition lane_choice := (bool*bool*lane_work)%type.
Definition neon_choice (c:lane_choice) :=let '(ms,fs,w):=c in neon_lane ms fs w.
Definition rvv_choice (c:lane_choice) :=let '(_,_,w):=c in rvv_lane w.
Definition choice_wf (c:lane_choice) :=let '(_,_,w):=c in work_wf w.
Theorem recipe_outputs_equivalent : forall lanes,
 Forall choice_wf lanes ->outputs_related (map neon_choice lanes) (map rvv_choice lanes).
Proof.
 intros lanes H;induction H;constructor;[|assumption].
 destruct x as [[ms fs] w];cbn [neon_choice rvv_choice choice_wf] in *.
 apply lane_recipe_equivalent;assumption.
Qed.
Print Assumptions arbitrary_chunk_schedules.
Print Assumptions lane_recipe_equivalent.
Print Assumptions recipe_outputs_equivalent.
