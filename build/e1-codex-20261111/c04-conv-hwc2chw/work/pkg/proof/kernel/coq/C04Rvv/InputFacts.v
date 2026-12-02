(* Exact active input values, including the prefix and scalar slide endpoint. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model Memory.
From C04Actual Require Import SnapshotFacts.
From C04Rvv Require Import ActiveFacts TupleFacts.
Local Open Scope Z_scope.
Definition input_column F base x dx ci j :=bits32(get F(base+4*(3*(2*(x+j)+dx-1)+ci))).
Definition masked_column F base width x dx ci j :=
 if b_mask width(2*(x+j)+dx-1) then input_column F base x dx ci j else 0.
Lemma segment_column : forall vmax vl F base width x tails dx ci,
 0<=vl<=vmax ->0<=width ->0<=x ->6*(x+vl)<=3*width+6 ->
 Zlength tails=6*(vmax-vl) ->0<=dx<=1 ->0<=ci<3 ->
 active_eq vl
 (rv_vget_list vmax(3*dx+ci)
 (rv_vlseg6_list vmax vl(sublist(6*x)(3*width+6)(snapshot F(base-12)(3*width+6)))tails))
 (input_column F base x dx ci).
Proof.
 intros vmax vl F base width x tails dx ci HV HW HX HB HT HD HC j HJ.
 rewrite(segment_active vmax vl _ tails (3*dx+ci) HV HT ltac:(lia) j HJ).
 rewrite Znth_sublist by lia.
 change(bits32(Znth(6*j+(3*dx+ci)+6*x)(snapshot F(base-12)(3*width+6))fp32_zero)=input_column F base x dx ci j).
 rewrite Znth_snapshot by lia;unfold input_column;f_equal;f_equal;ring.
Qed.
Lemma slide_column : forall vl F base x ci A scalar tails,
 0<vl ->active_eq vl A(input_column F base x 0 ci) ->
 scalar=input_column F base x 2 ci(vl-1) ->
 active_eq vl(rv_vfslide1down_vf_list vl A scalar++tails)(input_column F base x 2 ci).
Proof.
 intros vl F base x ci A scalar tails HN HA HS j HJ.
 rewrite(active_slide_down vl A scalar tails (input_column F base x 0 ci) HA j HJ).
 destruct(Z.eqb_spec j(vl-1))as[->|Hne];[exact HS|].
 unfold input_column;f_equal;f_equal;ring.
Qed.
Lemma merge_column : forall vl F base width x dx ci zero raw mask tails,
 active_eq vl zero(fun _=>0) ->active_eq vl raw(input_column F base x dx ci) ->
 active_eq vl mask(fun j=>if b_mask width(2*(x+j)+dx-1)then 1 else 0) ->
 active_eq vl(rv_vmerge_vvm_list vl zero raw mask++tails)(masked_column F base width x dx ci).
Proof.
 intros vl F base width x dx ci zero raw mask tails HZ HR HM j HJ.
 rewrite(active_merge vl zero raw mask tails(fun _=>0)(input_column F base x dx ci)
 (fun j=>if b_mask width(2*(x+j)+dx-1)then 1 else 0) HZ HR HM j HJ).
 unfold masked_column;destruct(b_mask width(2*(x+j)+dx-1));reflexivity.
Qed.
Print Assumptions segment_column.
Print Assumptions slide_column.
Print Assumptions merge_column.
