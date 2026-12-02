From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C03Gemm Require Import GemmModel PackedHeap PackedFacts VectorModel.
From C03GemmGeometry Require Import FullModel.
Require Import RvvVector C03IgemmSupport.PackedLoad.
Local Open Scope Z_scope.
Lemma rvv_loaded_lane : forall vl L T j,
 0<=j<vl -> Znth j (rv_vle_f32_list vl L++T) 0=
 NeonLib.bits32(Znth j L (NeonLib.of32 0)).
Proof.
 intros. rewrite active_app_prefix with(vl:=vl) by (try apply Zlength_vle_f32;lia).
 unfold rv_vle_f32_list. rewrite Znth_vgen by assumption. reflexivity.
Qed.
Lemma rvv_loaded_bounds : forall vl L T,
 0<=vl -> 0<=vl<=Zlength(rv_vle_f32_list vl L++T) /\
 active_valid vl (rv_vle_f32_list vl L++T).
Proof.
 intros. split.
 - rewrite Zlength_app,Zlength_vle_f32 by assumption. pose proof(Zlength_nonneg T). lia.
 - intros j Hj. rewrite rvv_loaded_lane by assumption. apply NeonLib.bits32_range.
Qed.
Lemma rvv_packed_lane : forall n k W M g idx vl T j,
 0<n ->0<=k ->0<=g<group_count n k ->packed_wf n k W M ->
 0<=idx ->0<=j<vl ->0<=idx+j<8 ->8*(g/(k+1))+idx+j<n ->
 Znth j (rv_vle_f32_list vl
  (sublist idx (Znth g M 0) (sublist (8*g) (8*g+Znth g M 0) W))++T) 0=
 NeonLib.bits32(Znth (8*g+idx+j) W (NeonLib.of32 0)).
Proof.
 intros n k W M g idx vl T j Hn Hk Hg WF Hi Hj Hij Act.
 pose proof WF as [HW [_ HM]]. specialize(HM g Hg).
 pose proof(defined_prefix_length n k W M g Hn Hk Hg WF) as HL.
 assert(Hactive:idx+j<group_active n k g).
 { unfold group_active. apply Z.min_glb_lt;lia. }
 rewrite rvv_loaded_lane by assumption.
 rewrite Znth_sublist by lia.
 rewrite Znth_sublist by nia.
 replace(j+idx+8*g)with(8*g+idx+j)by ring. reflexivity.
Qed.
Theorem rvv_packed_bias_vec : forall n k b idx vl A W M T,
 0<n ->0<=k ->0<=b<GemmModel.panel_count n ->0<=idx ->0<=vl ->idx+vl<=8 ->
 packed_wf n k W M ->
 rvv_acc_vec vl n k 0 (8*b+idx) A W
 (rv_vle_f32_list vl (sublist idx (Znth (b*(k+1)) M 0)
  (sublist (8*(b*(k+1))) (8*(b*(k+1))+Znth (b*(k+1)) M 0) W))++T).
Proof.
 intros n k b idx vl A W M T Hn Hk Hb Hi Hv Hwidth WF.
 destruct(rvv_loaded_bounds vl (sublist idx (Znth (b*(k+1)) M 0)
  (sublist (8*(b*(k+1))) (8*(b*(k+1))+Znth (b*(k+1)) M 0) W)) T Hv) as [HL HR].
 apply bias_active_vec;[exact HL|exact HR|]. intros j Hj Act.
 assert(Hg:0<=b*(k+1)<group_count n k).
 { replace(b*(k+1))with(b*(k+1)+0)by ring. apply group_bounds;assumption || lia. }
 rewrite(rvv_packed_lane n k W M (b*(k+1)) idx vl T j Hn Hk Hg WF Hi Hj ltac:(lia)).
 - unfold bias_index. change(NeonLib.bits32(Znth(8*(b*(k+1))+idx+j)W(NeonLib.of32 0))=
     NeonLib.bits32(Znth(FullModel.packed_bias_index k (8*b+idx+j))W(NeonLib.of32 0))).
   replace(8*b+idx+j)with(8*b+(idx+j))by ring.
   rewrite FullModel.panel_lane_global_index by lia. unfold FullModel.panel_wbase.
   replace(8*(k+1)*b+(idx+j))with(8*(b*(k+1))+idx+j)by ring. reflexivity.
 - replace(b*(k+1))with(b*(k+1)+0)by ring. rewrite group_quotient by lia. lia.
Qed.
Theorem rvv_packed_weight_vec : forall n k b d idx vl W M T,
 0<n ->0<=k ->0<=b<GemmModel.panel_count n ->0<=d<k ->
 0<=idx ->0<=vl ->idx+vl<=8 ->packed_wf n k W M ->
 rvv_weights_vec vl n k d (8*b+idx) W
 (rv_vle_f32_list vl (sublist idx (Znth(b*(k+1)+1+d)M 0)
  (sublist(8*(b*(k+1)+1+d))(8*(b*(k+1)+1+d)+Znth(b*(k+1)+1+d)M 0)W))++T).
Proof.
 intros n k b d idx vl W M T Hn Hk Hb Hd Hi Hv Hwidth WF.
 destruct(rvv_loaded_bounds vl (sublist idx (Znth(b*(k+1)+1+d)M 0)
  (sublist(8*(b*(k+1)+1+d))(8*(b*(k+1)+1+d)+Znth(b*(k+1)+1+d)M 0)W)) T Hv) as [HL HR].
 split;[exact HL|]. split;[exact HR|]. intros j Hj Act.
 assert(Hg:0<=b*(k+1)+1+d<group_count n k).
 { replace(b*(k+1)+1+d)with(b*(k+1)+(1+d))by ring. apply group_bounds;assumption || lia. }
 rewrite(rvv_packed_lane n k W M (b*(k+1)+1+d) idx vl T j Hn Hk Hg WF Hi Hj ltac:(lia)).
 - unfold wbits,weight_index,bias_index.
   change(NeonLib.bits32(Znth(8*(b*(k+1)+1+d)+idx+j)W(NeonLib.of32 0))=
     NeonLib.bits32(Znth(FullModel.packed_bias_index k (8*b+idx+j)+8*(d+1))W(NeonLib.of32 0))).
   replace(8*b+idx+j)with(8*b+(idx+j))by ring.
   rewrite FullModel.panel_lane_global_index by lia. unfold FullModel.panel_wbase.
   replace(8*(k+1)*b+(idx+j)+8*(d+1))with(8*(b*(k+1)+1+d)+idx+j)by ring. reflexivity.
 - replace(b*(k+1)+1+d)with(b*(k+1)+(1+d))by ring. rewrite group_quotient by lia. lia.
Qed.
Print Assumptions rvv_packed_bias_vec.
Print Assumptions rvv_packed_weight_vec.
