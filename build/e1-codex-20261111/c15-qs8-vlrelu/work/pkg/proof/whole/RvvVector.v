From Coq Require Import ZArith Lia List.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qlr Require Import Model SemanticFacts ListFacts RvvSemantic.
Import ListNotations. Local Open Scope Z_scope.

Definition rv_fixed_block vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ :=
 let X:=rv_vle_s8_list vl L++T0 in
 let M:=rv_vmsgt_s8_list vl X z++TM in
 let D:=rv_vwsub8_16_list vl X z++TD in
 let B:=rv_vmerge_vxm16_list vl (rv_vmv_v_x_u16_list N (-nm)) (-pm) M++TB in
 let D1:=rv_vrsub16_list vl D 0++TD1 in
 let S:=rv_vsll16_list vl D1 7++TS in
 let R:=rv_vsmul16_vv_list vl S B 0++TR in
 let Q:=rv_vsadd16_list vl R o++TQ in
 rv_vnclip_16_8_general_list vl Q 0 0.

Lemma bits_length : forall n z pm nm o L,
 0<=n<=Zlength L -> Zlength(qlr_bits n z pm nm o L)=n.
Proof.
 intros. unfold qlr_bits. rewrite Zlength_correct,length_map,length_firstn.
 rewrite Zlength_correct in H. rewrite Nat.min_l by lia. lia.
Qed.
Lemma bits_nth : forall n z pm nm o L j,
 0<=j<n -> n<=Zlength L ->
 Znth j(qlr_bits n z pm nm o L)0=unsigned_last_nbits(qlr_neon_lane(Znth j L 0)z pm nm o)8.
Proof.
 intros. unfold qlr_bits. rewrite Znth_map0.
 - f_equal. f_equal. unfold Znth. apply nth_firstn. lia.
 - rewrite Zlength_correct,length_firstn. rewrite Zlength_correct in H0. lia.
Qed.
Lemma fixed_block_length : forall vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ,
 0<=vl -> Zlength(rv_fixed_block vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ)=vl.
Proof. intros. unfold rv_fixed_block,rv_vnclip_16_8_general_list. apply Zlength_vmap1. assumption. Qed.
Lemma fixed_block_nth : forall vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ j,
 0<=j<vl -> vl<=N ->
 Znth j(rv_fixed_block vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ)0=
 rv_fixed_formula(Znth j L 0)z pm nm o.
Proof.
 intros. unfold rv_fixed_block,rv_vle_s8_list,rv_vmsgt_s8_list,rv_vwsub8_16_list,
 rv_vmerge_vxm16_list,rv_vmv_v_x_u16_list,rv_vrsub16_list,rv_vsll16_list,
 rv_vsmul16_vv_list,rv_vsadd16_list,rv_vnclip_16_8_general_list,vmap1,vmap2.
 repeat first [rewrite Znth_app_l by (repeat rewrite Zlength_vgen by lia;lia)
              |rewrite Znth_vgen by lia].
 reflexivity.
Qed.
Theorem fixed_block_values : forall vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ,
 0<=vl<=N -> vl<=Zlength L -> qlr_byte_list L -> -128<=z<=127 -> -128<=o<=127 ->
 rv_fixed_block vl N L z pm nm o T0 TM TD TB TD1 TS TR TQ=
 qlr_bits vl z pm nm o L.
Proof.
 intros. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite fixed_block_length,bits_length by lia. reflexivity.
 - intros j Hj. rewrite fixed_block_length in Hj by lia.
   rewrite fixed_block_nth by lia. rewrite bits_nth by lia.
   apply rv_fixed_formula_values;try assumption. apply byte_list_nth;assumption||lia.
Qed.
Print Assumptions fixed_block_values.

Lemma lane_range : forall x z pm nm o,-128<=qlr_neon_lane x z pm nm o<=127.
Proof. intros. unfold qlr_neon_lane,qcv_neon_lane. apply qcv_sat8_range. Qed.
Lemma qlr_s8_bits : forall x z pm nm o,
 RvvModel.s8(unsigned_last_nbits(qlr_neon_lane x z pm nm o)8)=qlr_neon_lane x z pm nm o.
Proof.
 intros. unfold unsigned_last_nbits.
 change(RvvModel.s8(RvvModel.u8(qlr_neon_lane x z pm nm o))=qlr_neon_lane x z pm nm o).
 rewrite rv_u8_idem. apply rv_s8_id. apply lane_range.
Qed.
Lemma bits_store : forall n z pm nm o L T,
 0<=n<=Zlength L ->
 rv_vse_s8_list n (qlr_bits n z pm nm o L++T)=qlr_values n z pm nm o L.
Proof.
 intros. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite Zlength_vse_s8,values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_vse_s8 in Hj by lia.
   unfold rv_vse_s8_list. rewrite Znth_vgen by lia.
   rewrite Znth_app_l by (rewrite bits_length by lia;lia).
   rewrite bits_nth,values_nth by lia. apply qlr_s8_bits.
Qed.
Lemma list_len_zero : forall(T:list Z),Zlength T=0 -> T=[].
Proof. intros T H. destruct T;auto. rewrite Zlength_cons in H. pose proof(Zlength_nonneg T). lia. Qed.
Lemma byte_list_sublist : forall lo hi A,
 qlr_byte_list A -> qlr_byte_list(sublist lo hi A).
Proof. intros. unfold sublist. apply byte_list_skipn,byte_list_firstn. assumption. Qed.
Print Assumptions bits_store.
