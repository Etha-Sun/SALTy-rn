From KernelRvv Require Import Tactics.
From MaxPool Require Import WindowFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma c05_rvv_read_word : forall F p vl j,
 0<=j<vl ->Znth j(rv_vle_f32_list vl(sublist 0 vl(mp_read_values F p vl)))0=
 bits32(mp_get F(p+4*j)).
Proof. intros;unfold rv_vle_f32_list;rewrite Znth_vgen by lia.
 rewrite Znth_sublist0 by lia;unfold mp_read_values.
 rewrite mp_values_n_Znth by(rewrite Z2Nat.id by lia;lia);reflexivity. Qed.
Lemma c05_rvv_read_row : forall F PT table offset row channel vl T j,
 0<=j<vl ->
 Znth j(app(rv_vle_f32_list vl(sublist 0 vl(mp_read_values F(mp_rvv_row_cursor PT table offset row channel)vl)))T)0=
 mp_rvv_input_word F PT table offset row(channel+j).
Proof. intros;rewrite app_Znth1 by(rewrite Zlength_vle_f32 by lia;lia).
 rewrite c05_rvv_read_word by lia.
 unfold mp_rvv_row_cursor,mp_rvv_input_word;f_equal;f_equal;lia. Qed.
Lemma c05_rvv_acc_step : forall F PT table offset channel vl processed V R T,
 1<=processed ->mp_rvv_acc_rel F PT table offset channel vl processed V ->
 (forall j,0<=j<vl ->Znth j R 0=mp_rvv_input_word F PT table offset processed(channel+j)) ->
 mp_rvv_acc_rel F PT table offset channel vl(processed+1)(app(rv_vfmax_vv_list vl V R)T).
Proof.
 intros F PT table offset channel vl processed V R T Hp HV HR j Hj.
 rewrite app_Znth1 by(unfold rv_vfmax_vv_list;rewrite Zlength_vmap2 by lia;lia).
 unfold rv_vfmax_vv_list,vmap2;rewrite Znth_vgen by lia.
 rewrite(HV j Hj),(HR j Hj),mp_rvv_acc_step by lia;reflexivity.
Qed.
Lemma c05_rvv_clamp : forall F PT table offset K channel vl lo hi V T1 T2,
 mp_rvv_acc_rel F PT table offset channel vl(mp_pointer_count K)V ->
 mp_rvv_clamp_rel F PT table offset K channel vl lo hi
 (app(rv_vfmin_vf_list vl(app(rv_vfmax_vf_list vl V(bits32 lo))T1)(bits32 hi))T2).
Proof.
 intros F PT table offset K channel vl lo hi V T1 T2 HV j Hj.
 rewrite app_Znth1 by(unfold rv_vfmin_vf_list;rewrite Zlength_vmap1 by lia;lia).
 unfold rv_vfmin_vf_list,vmap1;rewrite Znth_vgen by lia.
 rewrite app_Znth1 by(unfold rv_vfmax_vf_list;rewrite Zlength_vmap1 by lia;lia).
 unfold rv_vfmax_vf_list,vmap1;rewrite Znth_vgen by lia.
 rewrite(HV j Hj);reflexivity.
Qed.
Lemma c05_Zseq_range : forall n start j,
 In j(Zseq start n)->start<=j<start+Z.of_nat n.
Proof. induction n;intros;[contradiction|].
 cbn[Zseq]in H;destruct H as[H|H];[subst;rewrite Nat2Z.inj_succ;lia|].
 specialize(IHn _ _ H);rewrite Nat2Z.inj_succ;lia. Qed.
Lemma c05_rvv_store_clamped : forall F PT table offset K channel vl lo hi V,
 0<=vl ->mp_rvv_clamp_rel F PT table offset K channel vl lo hi V ->
 rv_vse_f32_list vl V=mp_rvv_numeric_floats F PT table offset K channel vl lo hi.
Proof.
 intros F PT table offset K channel vl lo hi V Hvl HV.
 unfold rv_vse_f32_list,mp_rvv_numeric_floats,vgen;rewrite List.map_map.
 apply List.map_ext_in;intros j Hj;f_equal;apply HV.
 pose proof(c05_Zseq_range _ _ _ Hj);rewrite Z2Nat.id in H by lia;lia.
Qed.
Print Assumptions c05_rvv_read_word.
Print Assumptions c05_rvv_read_row.
Print Assumptions c05_rvv_acc_step.
Print Assumptions c05_rvv_clamp.
Print Assumptions c05_Zseq_range.
Print Assumptions c05_rvv_store_clamped.
Lemma c05_rvv_pixel_row : forall F U PT table offset K channels row channel width,
 mp_pixel_readable_any F U PT table offset K channels ->
 (forall i,0<=i<mp_pointer_count K ->mp_c031_add(mp_ptr_get PT(table+8*i))(offset+4*channels)) ->
 0<=offset ->0<=row<mp_pointer_count K ->0<=channel ->0<=width ->channel+width<=channels ->
 mp_window F(mp_rvv_row_cursor PT table offset row channel)width /\
 mp_ptr_get PT(table+8*row)+mp_u64(offset+channel*4)=mp_rvv_row_cursor PT table offset row channel.
Proof.
 intros F U PT table offset K channels row channel width HP HA Ho Hr Hc Hw Hb;split.
 - unfold mp_rvv_row_cursor;eapply mp_window_suffix;[eapply mp_any_active;[exact HP|exact Hr]|exact Hc|exact Hw|exact Hb].
 - unfold mp_rvv_row_cursor;replace(channel*4)with(4*channel)by ring.
   symmetry;apply(mp_c031_channel_address _ _ _ channels Ho);[lia|apply HA;exact Hr].
Qed.
Print Assumptions c05_rvv_pixel_row.
Lemma c05_rvv_geometry_row : forall F U PT W pixels K channels table offset stride inc output outinc pixel row channel width,
 mp_geometry_any F U PT W pixels K channels table offset stride inc output outinc ->
 mp_c031_geometry PT pixels K channels table offset stride inc output outinc ->
 0<=pixel<pixels ->0<=row<mp_pointer_count K ->0<=channel ->0<=width ->channel+width<=channels ->
 mp_window F(mp_rvv_row_cursor PT(mp_table_at table inc pixel)(mp_offset_at offset stride pixel)row channel)width /\
 mp_ptr_get PT(mp_table_at table inc pixel+8*row)+mp_u64(mp_offset_at offset stride pixel+channel*4)=
 mp_rvv_row_cursor PT(mp_table_at table inc pixel)(mp_offset_at offset stride pixel)row channel.
Proof.
 intros F U PT W pixels K channels table offset stride inc output outinc pixel row channel width HG HC Hp Hr Hc Hw Hb.
 eapply c05_rvv_pixel_row.
 - exact(proj1(proj2 HG pixel Hp)).
 - intros i Hi;exact(proj1(proj2 HC)pixel i Hp Hi).
 - unfold mp_offset_at;pose proof(mp_u64_bounded(offset+stride*pixel))as H;unfold mp_word64 in H;lia.
 - exact Hr.
 - exact Hc.
 - exact Hw.
 - exact Hb.
Qed.
Print Assumptions c05_rvv_geometry_row.
Lemma c05_float_full_word : forall p n L,
 0<n ->FloatArray.full p n L |-- “mp_word64 p” && FloatArray.full p n L.
Proof.
 intros p n L Hn.
 assert(Hbound:FloatArray.full p n L |-- “mp_word64 p”).
 { prop_apply(FloatArray.full_Zlength p n L);Intros.
 match goal with HL:Zlength L=n |- _=>rewrite <-HL end.
 rewrite <-mp_float_cells_full.
 destruct L as[|a L].
 - cbn[mp_float_cells]in *;unfold derivable1,coq_prop;intros;rewrite Zlength_nil in *;lia.
 - cbn[mp_float_cells];prop_apply(valid_store_float p a);Intros.
   match goal with Hp:isvalidptr_float p |- _=>unfold isvalidptr_float in Hp;change addr_max_unsigned with 18446744073709551615 in Hp end.
   unfold derivable1,coq_prop;intros;unfold mp_word64;lia. }
 unfold derivable1,andp;intros m Hheap;split;[apply Hbound;exact Hheap|exact Hheap].
Qed.
Print Assumptions c05_float_full_word.
