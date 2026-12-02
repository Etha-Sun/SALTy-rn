From KernelNeon Require Import Tactics TableFacts.
From MaxPool Require Import NanProjection KernelFacts MemoryViews KernelWrite WriteFacts MemoryFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition c05_neon_tree (V:Z->list Z) : list Z :=
 n_vmaxq_f32
  (n_vmaxq_f32(n_vmaxq_f32(V 2)(V 3))(n_vmaxq_f32(V 4)(V 5)))
  (n_vmaxq_f32(n_vmaxq_f32(n_vmaxq_f32(V 0)(V 1))(V 8))(n_vmaxq_f32(V 6)(V 7))).
Definition c05_neon_first V lo hi :=
 n_vminq_f32(n_vmaxq_f32(c05_neon_tree V)(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi).
Definition c05_neon_more P V hi :=
 n_vminq_f32(n_vmaxq_f32 P(c05_neon_tree V))(n_vdupq_n_f32 hi).
Lemma c05_bits_extreme : forall minimum a b,
 bits32(mp_arm minimum a b)=mp_nl_op minimum(bits32 a)(bits32 b).
Proof.
 intros;change(bits_of_fp32(fp32_of_bits(mp_nl_op minimum(bits32 a)(bits32 b)))=mp_nl_op minimum(bits32 a)(bits32 b)).
 apply mp_bits_of_fp32_of_bits.
 pose proof(mp_nl_op_range minimum(bits32 a)(bits32 b)
 ltac:(pose proof(mp_fp32_bits_range a);unfold bits32;lia)
 ltac:(pose proof(mp_fp32_bits_range b);unfold bits32;lia));lia.
Qed.
Lemma c05_bits_max : forall a b,bits32(mp_max a b)=nl_fmax(bits32 a)(bits32 b).
Proof. intros;exact(c05_bits_extreme false a b). Qed.
Lemma c05_bits_min : forall a b,bits32(mp_min a b)=nl_fmin(bits32 a)(bits32 b).
Proof. intros;exact(c05_bits_extreme true a b). Qed.
Lemma c05_neon_max_lane : forall A B j,0<=j<4 ->
 Znth j(n_vmaxq_f32 A B)0=nl_fmax(Znth j A 0)(Znth j B 0).
Proof. intros;unfold n_vmaxq_f32,map2;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma c05_neon_min_lane : forall A B j,0<=j<4 ->
 Znth j(n_vminq_f32 A B)0=nl_fmin(Znth j A 0)(Znth j B 0).
Proof. intros;unfold n_vminq_f32,map2;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma c05_neon_dup_lane : forall a j,0<=j<4 ->Znth j(n_vdupq_n_f32 a)0=bits32 a.
Proof. intros;unfold n_vdupq_n_f32,rep;rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma c05_neon_load_lane : forall F p j,0<=j<4 ->
 Znth j(n_vld1q_f32(mp_values4 F p))0=bits32(mp_get F(p+4*j)).
Proof. intros;unfold n_vld1q_f32;rewrite Znth_ngen by lia.
 unfold mp_values4;rewrite mp_values_n_Znth by lia;reflexivity. Qed.
Lemma c05_neon_tree_lane : forall V v j,
 (forall row,0<=row<9 ->Znth j(V row)0=bits32(v row)) ->0<=j<4 ->
 Znth j(c05_neon_tree V)0=bits32(mp_tree9 v).
Proof.
 intros V v j HV Hj;unfold c05_neon_tree.
 repeat rewrite c05_neon_max_lane by lia.
 rewrite(HV 0 ltac:(lia)),(HV 1 ltac:(lia)),(HV 2 ltac:(lia)),(HV 3 ltac:(lia)),
 (HV 4 ltac:(lia)),(HV 5 ltac:(lia)),(HV 6 ltac:(lia)),(HV 7 ltac:(lia)),(HV 8 ltac:(lia)).
 unfold mp_tree9;cbv beta iota zeta;repeat rewrite c05_bits_max;reflexivity.
Qed.
Lemma c05_neon_first_lane : forall V v lo hi j,
 (forall row,0<=row<9 ->Znth j(V row)0=bits32(v row)) ->0<=j<4 ->
 Znth j(c05_neon_first V lo hi)0=bits32(mp_first lo hi(mp_tree9 v)).
Proof.
 intros V v lo hi j HV Hj;unfold c05_neon_first.
 rewrite c05_neon_min_lane,c05_neon_max_lane,!c05_neon_dup_lane by lia.
 rewrite(c05_neon_tree_lane V v j HV Hj).
 unfold mp_first;rewrite c05_bits_min,c05_bits_max;reflexivity.
Qed.
Lemma c05_neon_first_full : forall F PT table offset K done lo hi,
 c05_neon_first(fun row=>n_vld1q_f32(mp_values4 F(mp_row_cursor PT table offset K 0 row done)))lo hi=
 mp_neon_pass_vector F PT table offset K 0 done lo hi.
Proof.
 intros;apply(proj2(list_eq_ext _ _ 0));split.
 - unfold c05_neon_first,n_vminq_f32,map2,mp_neon_pass_vector.
 rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;assert(Hj4:0<=j<4)by
 (unfold c05_neon_first,n_vminq_f32,map2 in Hj;rewrite Zlength_ngen in Hj by lia;exact Hj).
 unfold mp_neon_pass_vector;rewrite Znth_vgen by lia.
 rewrite mp_after_groups_zero,mp_group_lane_rows.
 eapply c05_neon_first_lane;[|exact Hj4].
 intros row Hrow;rewrite c05_neon_load_lane by lia.
 unfold mp_row_cursor,mp_load_lane;f_equal;f_equal;ring.
Qed.
Print Assumptions c05_bits_extreme.
Print Assumptions c05_bits_max.
Print Assumptions c05_bits_min.
Print Assumptions c05_neon_max_lane.
Print Assumptions c05_neon_min_lane.
Print Assumptions c05_neon_dup_lane.
Print Assumptions c05_neon_load_lane.
Print Assumptions c05_neon_tree_lane.
Print Assumptions c05_neon_first_lane.
Print Assumptions c05_neon_first_full.
Lemma c05_neon_store_pass : forall F PT table offset K group done lo hi,
 n_vst1q_f32(mp_neon_pass_vector F PT table offset K group done lo hi)=
 vgen 4(fun j=>mp_after_groups F PT table offset K group(done+j)lo hi).
Proof.
 intros;apply(proj2(list_eq_ext _ _ mp_zero));split.
 - unfold n_vst1q_f32;rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;assert(Hj4:0<=j<4)by(unfold n_vst1q_f32 in Hj;rewrite Zlength_ngen in Hj by lia;exact Hj).
   unfold n_vst1q_f32;rewrite Znth_ngen by lia;unfold lane,mp_neon_pass_vector.
   rewrite !Znth_vgen by lia;apply mp_fp32_of_bits_of_fp32.
Qed.
Print Assumptions c05_neon_store_pass.
Lemma c05_neon_more_lane : forall P V prev v hi j,
 Znth j P 0=bits32 prev ->
 (forall row,0<=row<9 ->Znth j(V row)0=bits32(v row)) ->0<=j<4 ->
 Znth j(c05_neon_more P V hi)0=bits32(mp_more hi prev(mp_tree9 v)).
Proof.
 intros P V prev v hi j HP HV Hj;unfold c05_neon_more.
 rewrite c05_neon_min_lane,c05_neon_max_lane,c05_neon_dup_lane by lia.
 rewrite HP,(c05_neon_tree_lane V v j HV Hj).
 unfold mp_more;rewrite c05_bits_min,c05_bits_max;reflexivity.
Qed.
Lemma c05_neon_more_full : forall F PT table offset K group done lo hi P,
 0<=group ->
 (forall j,0<=j<4 ->Znth j P 0=bits32(mp_after_groups F PT table offset K group(done+j)lo hi)) ->
 c05_neon_more P(fun row=>n_vld1q_f32(mp_values4 F(mp_row_cursor PT table offset K(group+1)row done)))hi=
 mp_neon_pass_vector F PT table offset K(group+1)done lo hi.
Proof.
 intros F PT table offset K group done lo hi P Hg HP;apply(proj2(list_eq_ext _ _ 0));split.
 - unfold c05_neon_more,n_vminq_f32,map2,mp_neon_pass_vector.
   rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;assert(Hj4:0<=j<4)by(unfold c05_neon_more,n_vminq_f32,map2 in Hj;rewrite Zlength_ngen in Hj by lia;exact Hj).
   unfold mp_neon_pass_vector;rewrite Znth_vgen by lia.
   rewrite mp_after_groups_successor by exact Hg;rewrite mp_group_lane_rows.
   eapply c05_neon_more_lane;[apply HP;exact Hj4| |exact Hj4].
   intros row Hrow;rewrite c05_neon_load_lane by lia.
   unfold mp_row_cursor,mp_load_lane;f_equal;f_equal;ring.
Qed.
Lemma c05_pass_old_cell : forall F PT old table offset output K channels group done lo hi channel,
 0<group ->0<=done<=channel ->0<=channel<channels ->
 mp_pass_partial F PT old table offset output K channels group done lo hi(output+4*channel)=
 Some(mp_after_groups F PT table offset K(group-1)channel lo hi).
Proof.
 intros;unfold mp_pass_partial.
 assert(Eg:(group=?0)=false)by(apply Z.eqb_neq;lia);rewrite Eg.
 rewrite mp_write_outside by(try lia;intros;lia).
 unfold mp_pass_complete;apply mp_write_inside;lia.
Qed.
Lemma c05_output_mixed_active : forall O p R count value,
 0<=count<=4 ->n_vld1q_f32_mix_rel 0(mp_output_cells4 O p)R ->
 (forall j,0<=j<count ->O(p+4*j)=Some(value j)) ->
 forall j,0<=j<count ->Znth j R 0=bits32(value j).
Proof.
 intros O p R count value Hcount HR HO j Hj.
 unfold n_vld1q_f32_mix_rel,relb_ld1q_mix in HR.
 apply Bool.andb_true_iff in HR;destruct HR as[Hlen HR].
 pose proof(c05_forall_lanes_point 4 _ j HR ltac:(lia))as HL.
 apply Bool.andb_true_iff in HL;destruct HL as[Hrange Hknown].
 unfold lane,mp_output_cells4 in Hknown;rewrite Z.add_0_l in Hknown.
 rewrite mp_ovalues_n_Znth in Hknown by lia;rewrite(HO j Hj)in Hknown.
 apply Z.eqb_eq in Hknown;exact Hknown.
Qed.
Lemma c05_input_mixed_active : forall F p R count,
 0<=count<=4 ->mp_window F p count ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F p)R ->
 forall j,0<=j<count ->Znth j R 0=bits32(mp_get F(p+4*j)).
Proof.
 intros F p R count Hcount HW HR.
 change(n_vld1q_f32_mix_rel 0(mp_output_cells4(mp_lookup F)p)R)in HR.
 eapply c05_output_mixed_active;[exact Hcount|exact HR|].
 intros j Hj;apply mp_lookup_present;apply(mp_window_index F p count j HW Hj).
Qed.
Print Assumptions c05_neon_more_lane.
Print Assumptions c05_neon_more_full.
Print Assumptions c05_pass_old_cell.
Print Assumptions c05_output_mixed_active.
Print Assumptions c05_input_mixed_active.

Lemma c05_neon_first_active : forall F PT table offset K done count lo hi V,
 0<=count<=4 ->
 (forall row,0<=row<9 ->mp_window F(mp_row_cursor PT table offset K 0 row done)count) ->
 (forall row,0<=row<9 ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F(mp_row_cursor PT table offset K 0 row done))(V row)) ->
 mp_neon_active F PT table offset K 0 done count lo hi(c05_neon_first V lo hi).
Proof.
 intros F PT table offset K done count lo hi V HC HW HR j Hj.
 rewrite mp_after_groups_zero,mp_group_lane_rows.
 apply c05_neon_first_lane;[|lia].
 intros row Hrow;rewrite(c05_input_mixed_active F _ _ count HC(HW row Hrow)(HR row Hrow)j Hj).
 unfold mp_row_cursor,mp_load_lane;f_equal;f_equal;ring.
Qed.
Lemma c05_neon_more_active : forall F PT table offset K group done count lo hi V P,
 0<=group ->0<=count<=4 ->
 (forall row,0<=row<9 ->mp_window F(mp_row_cursor PT table offset K(group+1)row done)count) ->
 (forall row,0<=row<9 ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F(mp_row_cursor PT table offset K(group+1)row done))(V row)) ->
 (forall j,0<=j<count ->Znth j P 0=bits32(mp_after_groups F PT table offset K group(done+j)lo hi)) ->
 mp_neon_active F PT table offset K(group+1)done count lo hi(c05_neon_more P V hi).
Proof.
 intros F PT table offset K group done count lo hi V P HG HC HW HR HP j Hj.
 rewrite mp_after_groups_successor by exact HG;rewrite mp_group_lane_rows.
 apply c05_neon_more_lane;[apply HP;exact Hj| |lia].
 intros row Hrow;rewrite(c05_input_mixed_active F _ _ count HC(HW row Hrow)(HR row Hrow)j Hj).
 unfold mp_row_cursor,mp_load_lane;f_equal;f_equal;ring.
Qed.
Print Assumptions c05_neon_first_active.
Print Assumptions c05_neon_more_active.
Lemma c05_store_low : forall V f,
 (forall j,0<=j<2 ->Znth j V 0=bits32(f j)) ->
 n_vst1_f32(n_vget_low_f32 V)=vgen 2 f.
Proof.
 intros V f HV;apply(proj2(list_eq_ext _ _ mp_zero));split.
 - unfold n_vst1_f32;rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;assert(Hj2:0<=j<2)by(unfold n_vst1_f32 in Hj;rewrite Zlength_ngen in Hj by lia;exact Hj).
 unfold n_vst1_f32;rewrite Znth_ngen by lia;unfold lane,n_vget_low_f32;
 rewrite Znth_ngen by lia;unfold lane;rewrite Znth_vgen by lia;rewrite HV by lia;apply mp_fp32_of_bits_of_fp32.
Qed.
Lemma c05_store_lane_low : forall V f,
 Znth 0 V 0=bits32(f 0) ->n_vst1_lane_f32(n_vget_low_f32 V)0=vgen 1 f.
Proof.
 intros V f HV;unfold n_vst1_lane_f32,lane,n_vget_low_f32.
 rewrite Znth_ngen by lia;unfold lane;rewrite HV,mp_fp32_of_bits_of_fp32.
 change([f 0]=[f(0+Z.of_nat 0)]);f_equal.
Qed.
Lemma c05_store_lane_high : forall V f,
 Znth 2 V 0=bits32(f 2) ->n_vst1_lane_f32(n_vget_high_f32 V)0=vgen 1(fun j=>f(2+j)).
Proof.
 intros V f HV;unfold n_vst1_lane_f32,lane,n_vget_high_f32.
 rewrite Znth_ngen by lia;unfold lane;change([NeonLib.of32(Znth 2 V 0)]=vgen 1(fun j=>f(2+j))).
 rewrite HV,mp_fp32_of_bits_of_fp32.
 change([f 2]=[f(2+(0+Z.of_nat 0))]);f_equal.
Qed.
Lemma c05_pass_tail_update : forall F PT old table offset output K channels group done lo hi,
 0<=done<=channels ->
 mp_write_n(mp_pass_partial F PT old table offset output K channels group done lo hi)
 (mp_output_cursor output done)(Z.to_nat(channels-done))
 (fun j=>mp_after_groups F PT table offset K group(done+j)lo hi)=
 mp_pass_complete F PT old table offset output K channels group lo hi.
Proof.
 intros;change(mp_write(mp_pass_partial F PT old table offset output K channels group done lo hi)
 (mp_output_cursor output done)(channels-done)
 (fun j=>mp_after_groups F PT table offset K group(done+j)lo hi)=
 mp_pass_complete F PT old table offset output K channels group lo hi).
 rewrite <-(mp_pass_partial_full F PT old table offset output K channels group lo hi ltac:(lia)).
 unfold mp_pass_partial,mp_output_cursor.
 pose proof(mp_write_append (if group=?0 then old else mp_pass_complete F PT old table offset output K channels(group-1)lo hi)output done(channels-done)
 (fun j=>mp_after_groups F PT table offset K group j lo hi)ltac:(lia)ltac:(lia))as HH.
 replace(done+(channels-done))with channels in HH by ring;exact HH.
Qed.
Print Assumptions c05_store_low.
Print Assumptions c05_store_lane_low.
Print Assumptions c05_store_lane_high.
Print Assumptions c05_pass_tail_update.
