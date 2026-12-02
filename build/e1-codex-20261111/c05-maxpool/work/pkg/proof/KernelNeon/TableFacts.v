From KernelNeon Require Import Tactics.
From Coq Require Import Bool.
From MaxPool Require Import MemoryFacts WordFacts WindowFacts.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Lemma c05_any_table : forall F U PT W pixels K channels table offset stride inc output outinc pixel,
 mp_geometry_any F U PT W pixels K channels table offset stride inc output outinc ->
 0<=pixel<pixels ->mp_ptr_window PT (mp_table_at table inc pixel)(mp_pointer_count K).
Proof. intros F U PT W pixels K channels table offset stride inc output outinc pixel [_ H] Hp.
 exact(proj1(proj1(H pixel Hp))). Qed.
Lemma c05_table_cell : forall PT table K idx,
 mp_ptr_window PT table(mp_pointer_count K)->0<=idx<mp_pointer_count K ->mp_ptr_present PT(table+8*idx).
Proof. intros PT table K idx [Ht[Hn HC]] Hi;exact(HC idx Hi). Qed.
Lemma c05_row_zero : forall PT table K,
 mp_row_pointer PT table K 0 0=mp_ptr_get PT table.
Proof. intros;unfold mp_row_pointer,mp_row_index;destruct(Z.ltb 0(K-9*0));f_equal;ring. Qed.
Lemma c05_first_cursor : forall table K,
 mp_table_read_cursor table K 0 1=table+8.
Proof. intros;unfold mp_table_read_cursor.
 assert(Z.max 1(Z.min(K-9*0)1)=1)by lia;rewrite H;ring. Qed.
Lemma c05_read_cursor : forall table K j,
 1<=j ->j<K ->mp_table_read_cursor table K 0 j=table+8*j.
Proof. intros;unfold mp_table_read_cursor.
 replace(K-9*0)with K by ring;rewrite Z.min_r,Z.max_r by lia;reflexivity. Qed.
Lemma c05_read_next : forall table K j,
 1<=j ->j<K ->mp_table_read_cursor table K 0(j+1)=table+8*j+8.
Proof. intros;unfold mp_table_read_cursor.
 replace(K-9*0)with K by ring;rewrite Z.min_r,Z.max_r by lia;ring. Qed.
Lemma c05_read_skip : forall table K j,
 1<=j ->K<=j ->mp_table_read_cursor table K 0(j+1)=mp_table_read_cursor table K 0 j.
Proof. intros;unfold mp_table_read_cursor.
 replace(K-9*0)with K by ring;rewrite !Z.min_l by lia;reflexivity. Qed.
Lemma c05_selected_read : forall PT table K j,
 j<K ->mp_row_pointer PT table K 0 j=mp_ptr_get PT(table+8*j).
Proof. intros;unfold mp_row_pointer,mp_row_index.
 replace(K-9*0)with K by ring;assert(E:(j<?K)=true)by(apply Z.ltb_lt;assumption);rewrite E;f_equal;ring. Qed.
Lemma c05_selected_alias : forall PT table K j,
 K<=j ->mp_row_pointer PT table K 0 j=mp_ptr_get PT table.
Proof. intros;unfold mp_row_pointer,mp_row_index.
 replace(K-9*0)with K by ring;assert(E:(j<?K)=false)by(apply Z.ltb_ge;assumption);rewrite E;f_equal;ring. Qed.
Print Assumptions c05_any_table.
Print Assumptions c05_table_cell.
Print Assumptions c05_row_zero.
Print Assumptions c05_first_cursor.
Print Assumptions c05_read_cursor.
Print Assumptions c05_read_next.
Print Assumptions c05_read_skip.
Print Assumptions c05_selected_read.
Print Assumptions c05_selected_alias.

Lemma c05_any_row_window : forall F U PT table offset K channels group tap start width,
 mp_pixel_readable_any F U PT table offset K channels ->
 0<=K ->0<=group ->0<=tap<9 ->(group=0\/9*group<K) ->
 0<=start ->0<=width ->start+width<=channels ->
 mp_window F(mp_row_cursor PT table offset K group tap start)width.
Proof.
 intros F U PT table offset K channels group tap start width HP HK Hg Htap Hgroup Hs Hw Hb.
 unfold mp_row_cursor,mp_row_base.
 eapply mp_window_suffix;[|exact Hs|exact Hw|exact Hb].
 eapply mp_any_active;[exact HP|].
 apply mp_row_index_in_range;assumption.
Qed.
Lemma c05_any_row_mixed : forall F U PT table offset K channels group tap start width,
 mp_pixel_readable_any F U PT table offset K channels ->
 0<=K ->0<=group ->0<=tap<9 ->(group=0\/9*group<K) ->
 0<=start ->0<=width ->start+width<=channels+3 ->
 mp_mixed_window F U(mp_row_cursor PT table offset K group tap start)width.
Proof.
 intros F U PT table offset K channels group tap start width HP HK Hg Htap Hgroup Hs Hw Hb.
 pose proof(mp_row_index_in_range K group tap HK Hg Htap Hgroup)as Hidx.
 pose proof(mp_any_active F U PT table offset K channels _ HP Hidx)as Hwin.
 destruct Hwin as[Hbase[Hch Hcells]].
 unfold mp_mixed_window,mp_row_cursor,mp_row_base;intros j Hj.
 replace(mp_u64(mp_ptr_get PT(table+8*mp_row_index K group tap)+offset)+4*start+4*j)
 with(mp_u64(mp_ptr_get PT(table+8*mp_row_index K group tap)+offset)+4*(start+j))by ring.
 destruct(Z_lt_ge_dec(start+j)channels).
 - left;apply Hcells;lia.
 - eapply mp_any_padding;[exact HP|exact Hidx|lia].
Qed.
Print Assumptions c05_any_row_window.
Print Assumptions c05_any_row_mixed.
Import ListNotations.
Lemma c05_forall_lanes_point : forall n p j,
 forall_lanes n p=true ->0<=j<n ->p j=true.
Proof.
 intros n p j H Hj;unfold forall_lanes in H.
 pose proof(proj1(@List.forallb_forall Z p (List.map Z.of_nat(List.seq 0(Z.to_nat n))))H)as Hall.
 apply Hall;apply in_map_iff;exists(Z.to_nat j);split.
 - rewrite Z2Nat.id by lia;reflexivity.
 - apply in_seq;split;[lia|].
   cbn;apply Nat2Z.inj_lt;rewrite !Z2Nat.id by lia;lia.
Qed.
Lemma c05_mix_initialized4 : forall a b c d R,
 n_vld1q_f32_mix_rel 0 [Some a;Some b;Some c;Some d] R ->
 R=n_vld1q_f32 [a;b;c;d].
Proof.
 intros a b c d R H.
 unfold n_vld1q_f32_mix_rel,relb_ld1q_mix in H.
 apply andb_true_iff in H;destruct H as[HL HR];apply Z.eqb_eq in HL.
 rewrite Zlength_correct in HL.
 assert(Hnat:List.length R=4%nat)by lia.
 destruct R as[|r0[|r1[|r2[|r3[|r4 rest]]]]];cbn in Hnat;try lia.
 pose proof(c05_forall_lanes_point 4 _ 0 HR ltac:(lia))as H0.
 pose proof(c05_forall_lanes_point 4 _ 1 HR ltac:(lia))as H1.
 pose proof(c05_forall_lanes_point 4 _ 2 HR ltac:(lia))as H2.
 pose proof(c05_forall_lanes_point 4 _ 3 HR ltac:(lia))as H3.
 change(andb(andb(Z.leb 0 r0)(Z.ltb r0 4294967296))(Z.eqb r0(bits32 a))=true)in H0.
 change(andb(andb(Z.leb 0 r1)(Z.ltb r1 4294967296))(Z.eqb r1(bits32 b))=true)in H1.
 change(andb(andb(Z.leb 0 r2)(Z.ltb r2 4294967296))(Z.eqb r2(bits32 c))=true)in H2.
 change(andb(andb(Z.leb 0 r3)(Z.ltb r3 4294967296))(Z.eqb r3(bits32 d))=true)in H3.
 repeat rewrite andb_true_iff in H0,H1,H2,H3.
 repeat match goal with H:_/\_ |- _=>destruct H end.
 repeat match goal with H:Z.eqb _ _=true |- _=>apply Z.eqb_eq in H end.
 subst r0 r1 r2 r3;reflexivity.
Qed.
Lemma c05_load_known4 : forall F p R,
 mp_window F p 4 ->n_vld1q_f32_mix_rel 0(mp_input_cells4 F p)R ->
 R=n_vld1q_f32(mp_values4 F p).
Proof.
 intros F p R HW HR;rewrite(mp_input_cells4_known F p HW)in HR.
 unfold mp_values4 in *;cbn[mp_values_n]in *.
 apply c05_mix_initialized4;exact HR.
Qed.
Print Assumptions c05_mix_initialized4.
Print Assumptions c05_load_known4.
Print Assumptions c05_forall_lanes_point.
Lemma c05_group_row_zero : forall PT table K group,
 mp_row_pointer PT table K group 0=mp_ptr_get PT(table+8*(9*group)).
Proof. intros;unfold mp_row_pointer,mp_row_index;destruct(Z.ltb 0(K-9*group));f_equal;ring. Qed.
Lemma c05_group_first_cursor : forall table K group,
 mp_table_read_cursor table K group 1=table+8*(9*group+1).
Proof. intros;unfold mp_table_read_cursor.
 assert(Z.max 1(Z.min(K-9*group)1)=1)by lia;rewrite H;ring. Qed.
Lemma c05_group_read_cursor : forall table K group j,
 1<=j ->j<K-9*group ->mp_table_read_cursor table K group j=table+8*(9*group+j).
Proof. intros;unfold mp_table_read_cursor;rewrite Z.min_r,Z.max_r by lia;reflexivity. Qed.
Lemma c05_group_read_next : forall table K group j,
 1<=j ->j<K-9*group ->mp_table_read_cursor table K group(j+1)=table+8*(9*group+j)+8.
Proof. intros;unfold mp_table_read_cursor;rewrite Z.min_r,Z.max_r by lia;ring. Qed.
Lemma c05_group_read_skip : forall table K group j,
 1<=j ->K-9*group<=j ->mp_table_read_cursor table K group(j+1)=mp_table_read_cursor table K group j.
Proof. intros;unfold mp_table_read_cursor;rewrite !Z.min_l by lia;reflexivity. Qed.
Lemma c05_group_selected_read : forall PT table K group j,
 j<K-9*group ->mp_row_pointer PT table K group j=mp_ptr_get PT(table+8*(9*group+j)).
Proof. intros;unfold mp_row_pointer,mp_row_index.
 assert(E:(j<?K-9*group)=true)by(apply Z.ltb_lt;assumption);rewrite E;reflexivity. Qed.
Lemma c05_group_selected_alias : forall PT table K group j,
 K-9*group<=j ->mp_row_pointer PT table K group j=mp_ptr_get PT(table+8*(9*group)).
Proof. intros;unfold mp_row_pointer,mp_row_index.
 assert(E:(j<?K-9*group)=false)by(apply Z.ltb_ge;assumption);rewrite E;f_equal;ring. Qed.
Print Assumptions c05_group_row_zero.
Print Assumptions c05_group_first_cursor.
Print Assumptions c05_group_read_cursor.
Print Assumptions c05_group_read_next.
Print Assumptions c05_group_read_skip.
Print Assumptions c05_group_selected_read.
Print Assumptions c05_group_selected_alias.
