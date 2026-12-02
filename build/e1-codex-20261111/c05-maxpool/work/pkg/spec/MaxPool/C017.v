(* [VEKTO-C-017], user-authorized non-NaN active inputs and parameters.
   Padding and initial output cells remain unrestricted. Exact bits observed. *)
From Coq Require Import ZArith List Lia.
From MaxPool Require Export CorrectionResult C031.
From MaxPool Require Import Model KernelState MemoryViews WindowFacts NanProjection Extrema CorrectionSpec CorrectionState CorrectionFacts KernelFacts RvvKernel.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Definition mp_c017 F PT pixels K channels table offset stride inc lo hi : Prop :=
 isnan(bits32 lo)=false /\ isnan(bits32 hi)=false /\
 forall pixel row channel,0<=pixel<pixels ->0<=row<mp_pointer_count K ->0<=channel<channels ->
 isnan(c05_raw_word F PT (mp_table_at table inc pixel)
 (mp_offset_at offset stride pixel) channel row)=false.

Lemma c017_eval : forall e,
 (forall v,In v(c05_leaves e)->0<=v<4294967296) ->
 (forall v,In v(c05_leaves e)->isnan v=false) ->isnan(c05_eval e)=false.
Proof.
 induction e as[v|b x IHx y IHy];intros HW HN.
 - apply HN;cbn;auto.
 - assert(HX:forall v,In v(c05_leaves x)->0<=v<4294967296)by(intros;apply HW;cbn;apply in_or_app;auto).
   assert(HY:forall v,In v(c05_leaves y)->0<=v<4294967296)by(intros;apply HW;cbn;apply in_or_app;auto).
   assert(NX:isnan(c05_eval x)=false)by(apply IHx;auto;intros;apply HN;cbn;apply in_or_app;auto).
   assert(NY:isnan(c05_eval y)=false)by(apply IHy;auto;intros;apply HN;cbn;apply in_or_app;auto).
   cbn[c05_eval];unfold mp_nl_op;destruct b.
   + rewrite mp_nl_min_rank by(auto using c05_eval_range).
     unfold mp_num_min;destruct(mp_rank _ <? mp_rank _);assumption.
   + rewrite mp_nl_max_rank by(auto using c05_eval_range).
     unfold mp_num_max;destruct(mp_rank _ <? mp_rank _);assumption.
Qed.

Lemma c017_tree_leaves : forall (P:Z->Prop) v,
 (forall tap,0<=tap<9->forall w,In w(c05_leaves(v tap))->P w)->
 forall w,In w(c05_leaves(c05_tree_expr v))->P w.
Proof.
 intros P v HV w Hw;cbn[c05_tree_expr c05_leaves]in Hw.
 repeat rewrite in_app_iff in Hw;destruct Hw as[[[H|H]|[H|H]]|[[[H|H]|H]|[H|H]]].
 all:first[solve[apply(HV 0);[lia|assumption]]|solve[apply(HV 1);[lia|assumption]]|solve[apply(HV 2);[lia|assumption]]|solve[apply(HV 3);[lia|assumption]]|solve[apply(HV 4);[lia|assumption]]|solve[apply(HV 5);[lia|assumption]]|solve[apply(HV 6);[lia|assumption]]|solve[apply(HV 7);[lia|assumption]]|solve[apply(HV 8);[lia|assumption]]].
Qed.
Lemma c017_groups : forall n v K lo hi,
 0<=K ->Z.of_nat n<=mp_extra_groups K ->
 (forall i,0<=i<mp_pointer_count K->isnan(v i)=false)->
 isnan lo=false->isnan hi=false->
 forall w,In w(c05_leaves(c05_groups_expr v K lo hi n))->isnan w=false.
Proof.
 induction n;intros v K lo hi HK Hg HV HL HH w Hw;cbn[c05_groups_expr c05_leaves]in Hw;
 repeat rewrite in_app_iff in Hw.
 - destruct Hw as[[Hw|Hw]|Hw];[|destruct Hw as[<-|[]];exact HL|destruct Hw as[<-|[]];exact HH].
   unfold c05_group_expr in Hw; eapply c017_tree_leaves with(P:=fun x=>isnan x=false)(v:=fun tap=>c05_leaf(v(mp_row_index K 0 tap)));[|exact Hw];intros tap Htap u Hu;destruct Hu as[<-|[]];apply HV.
   apply mp_row_index_in_range;try lia;left;reflexivity.
 - destruct Hw as[[Hw|Hw]|Hw];[exact(IHn v K lo hi HK ltac:(lia) HV HL HH w Hw)| |destruct Hw as[<-|[]];exact HH].
   unfold c05_group_expr in Hw; eapply c017_tree_leaves with(P:=fun x=>isnan x=false)(v:=fun tap=>c05_leaf(v(mp_row_index K (Z.of_nat(S n)) tap)));[|exact Hw];intros tap Htap u Hu;destruct Hu as[<-|[]];apply HV.
   apply mp_row_index_in_range;try lia;apply c05_last_group_active;lia.
Qed.

Lemma c017_numeric_lane : forall F PT table offset K channel lo hi,
 0<=K ->isnan(bits32 lo)=false->isnan(bits32 hi)=false->
 (forall row,0<=row<mp_pointer_count K->isnan(c05_raw_word F PT table offset channel row)=false)->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 mp_rvv_clamped_word F PT table offset K channel lo hi=bits32(mp_result_lane F PT table offset K channel lo hi).
Proof.
 intros F PT table offset K channel lo hi HK HL HH HN HB.
 pose proof(c05_numeric_grouped(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)HK
 (c05_raw_word_range F PT table offset channel)(c05_fp_word lo)(c05_fp_word hi))as HE.
 assert(Hfree:isnan(c05_eval(c05_groups_expr(c05_raw_word F PT table offset channel)K(bits32 lo)(bits32 hi)(Z.to_nat(mp_extra_groups K))))=false).
 { apply c017_eval.
   - apply c05_groups_leaves_bound;auto using c05_raw_word_range,c05_fp_word.
   - apply c017_groups;auto;rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;lia. }
 specialize(HE Hfree).
 rewrite c05_raw_rvv_prefix in HE by(intros;apply HB;unfold mp_pointer_count;rewrite Z2Nat.id in H by lia;lia).
 rewrite c05_groups_float in HE by(assumption||rewrite Z2Nat.id by apply mp_extra_groups_nonnegative;lia).
 rewrite Z2Nat.id in HE by apply mp_extra_groups_nonnegative;exact HE.
Qed.
Print Assumptions c017_eval.
Print Assumptions c017_tree_leaves.
Print Assumptions c017_groups.
Print Assumptions c017_numeric_lane.

Lemma c017_Zseq_range : forall n start j,
 In j(Zseq start n)->start<=j<start+Z.of_nat n.
Proof. induction n;intros;[contradiction|].
 cbn[Zseq]in H;destruct H as[H|H];[subst;rewrite Nat2Z.inj_succ;lia|].
 specialize(IHn _ _ H);rewrite Nat2Z.inj_succ;lia. Qed.
Lemma c017_numeric_chunk : forall F PT table offset K channel vl lo hi,
 0<=K ->0<=vl ->isnan(bits32 lo)=false ->isnan(bits32 hi)=false ->
 (forall row j,0<=row<mp_pointer_count K ->0<=j<vl ->
 isnan(c05_raw_word F PT table offset (channel+j) row)=false) ->
 (forall row,0<=row<mp_pointer_count K->mp_u64(mp_ptr_get PT(table+8*row)+offset)=mp_ptr_get PT(table+8*row)+offset)->
 mp_rvv_numeric_floats F PT table offset K channel vl lo hi=
 vgen vl(fun j=>mp_result_lane F PT table offset K(channel+j)lo hi).
Proof.
 intros F PT table offset K channel vl lo hi HK Hvl HL HH HN HB.
 unfold mp_rvv_numeric_floats,vgen;rewrite List.map_map;apply List.map_ext_in.
 intros j Hj;pose proof(c017_Zseq_range (Z.to_nat vl) 0 j Hj)as HR.
 rewrite Z2Nat.id in HR by lia.
 rewrite c017_numeric_lane by(auto;intros;apply HN;lia).
 apply mp_fp32_of_bits_of_fp32.
Qed.
Print Assumptions c017_numeric_chunk.
