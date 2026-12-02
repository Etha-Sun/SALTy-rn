From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Gemm Require Import GemmModel PackedHeap PackedFacts VectorModel.
From C03GemmGeometry Require Import FullModel.
Local Open Scope Z_scope.

Lemma group_quotient : forall k b d,0<=k ->0<=d<=k ->
 (b*(k+1)+d)/(k+1)=b.
Proof.
 intros. replace (b*(k+1)+d) with (d+b*(k+1)) by ring.
 rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma group_bounds : forall n k b d,0<n ->0<=k ->
 0<=b<GemmModel.panel_count n ->0<=d<=k ->
 0<=b*(k+1)+d<group_count n k.
Proof. intros. unfold group_count. nia. Qed.

Theorem packed_load_lane : forall n k W M g idx R j,
 0<n ->0<=k ->0<=g<group_count n k ->packed_wf n k W M ->
 0<=j<4 ->0<=idx+j<8 ->8*(g/(k+1))+idx+j<n ->
 n_vld1q_f32_part_rel idx (Znth g M 0)
   (sublist (8*g) (8*g+Znth g M 0) W) R ->
 lane j R=NeonLib.bits32(Znth (8*g+idx+j) W (NeonLib.of32 0)).
Proof.
 intros n k W M g idx R j Hn Hk Hg WF Hj Hij Act Load.
 pose proof WF as [_ [_ HM]]. specialize(HM g Hg).
 assert(Hactive:idx+j<group_active n k g).
 { unfold group_active. apply Z.min_glb_lt;lia. }
 rewrite (partial_active_lane idx (Znth g M 0) _ R j Hj ltac:(lia) Load).
 rewrite Znth_sublist by (destruct WF as [HW _];nia).
 replace (idx+j+8*g) with (8*g+idx+j) by ring. reflexivity.
Qed.

Theorem packed_bias_vec : forall n k b idx A W M R,
 0<n ->0<=k ->0<=b<GemmModel.panel_count n ->0<=idx ->idx+4<=8 ->
 packed_wf n k W M ->
 n_vld1q_f32_part_rel idx (Znth (b*(k+1)) M 0)
  (sublist (8*(b*(k+1))) (8*(b*(k+1))+Znth (b*(k+1)) M 0) W) R ->
 acc_vec n k 0 (8*b+idx) A W R.
Proof.
 intros n k b idx A W M R Hn Hk Hb Hi Hwidth WF Load.
 destruct(partial_load_valid _ _ _ _ Load) as [HL HR].
 apply bias_acc_vec;[exact HL|exact HR|]. intros j Hj Act.
 assert(Hg:0<=b*(k+1)<group_count n k).
 { replace (b*(k+1)) with (b*(k+1)+0) by ring. apply group_bounds;assumption || lia. }
 rewrite(packed_load_lane n k W M (b*(k+1)) idx R j Hn Hk Hg WF Hj ltac:(lia)).
 - unfold bias_index. change (NeonLib.bits32(Znth (8*(b*(k+1))+idx+j) W (NeonLib.of32 0))=
     NeonLib.bits32(Znth (FullModel.packed_bias_index k (8*b+idx+j)) W (NeonLib.of32 0))).
   replace (8*b+idx+j) with (8*b+(idx+j)) by ring.
   rewrite FullModel.panel_lane_global_index by lia. unfold FullModel.panel_wbase.
   replace (8*(k+1)*b+(idx+j)) with (8*(b*(k+1))+idx+j) by ring. reflexivity.
 - replace (b*(k+1)) with (b*(k+1)+0) by ring.
   rewrite group_quotient by lia. lia.
 - exact Load.
Qed.

Theorem packed_weight_vec : forall n k b d idx W M R,
 0<n ->0<=k ->0<=b<GemmModel.panel_count n ->0<=d<k ->
 0<=idx ->idx+4<=8 ->packed_wf n k W M ->
 n_vld1q_f32_part_rel idx (Znth (b*(k+1)+1+d) M 0)
  (sublist (8*(b*(k+1)+1+d)) (8*(b*(k+1)+1+d)+Znth (b*(k+1)+1+d) M 0) W) R ->
 weights_vec n k d (8*b+idx) W R.
Proof.
 intros n k b d idx W M R Hn Hk Hb Hd Hi Hwidth WF Load.
 destruct(partial_load_valid _ _ _ _ Load) as [HL HR]. split;[exact HL|]. split;[exact HR|].
 intros j Hj Act.
 assert(Hg:0<=b*(k+1)+1+d<group_count n k).
 { replace (b*(k+1)+1+d) with (b*(k+1)+(1+d)) by ring. apply group_bounds;assumption || lia. }
 rewrite(packed_load_lane n k W M (b*(k+1)+1+d) idx R j Hn Hk Hg WF Hj ltac:(lia)).
 - unfold wbits,weight_index,bias_index.
   change (NeonLib.bits32(Znth (8*(b*(k+1)+1+d)+idx+j) W (NeonLib.of32 0))=
    NeonLib.bits32(Znth (FullModel.packed_bias_index k (8*b+idx+j)+8*(d+1)) W (NeonLib.of32 0))).
   replace (8*b+idx+j) with (8*b+(idx+j)) by ring.
   rewrite FullModel.panel_lane_global_index by lia. unfold FullModel.panel_wbase.
   replace (8*(k+1)*b+(idx+j)+8*(d+1)) with (8*(b*(k+1)+1+d)+idx+j) by ring. reflexivity.
 - replace (b*(k+1)+1+d) with (b*(k+1)+(1+d)) by ring.
   rewrite group_quotient by lia. lia.
 - exact Load.
Qed.

Set Printing All.
Print Assumptions group_quotient.
Print Assumptions group_bounds.
Print Assumptions packed_load_lane.
Print Assumptions packed_bias_vec.
Print Assumptions packed_weight_vec.
