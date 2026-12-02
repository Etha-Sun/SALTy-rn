From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelNeonStep.
Require Import KernelUpdate NeonLib.NeonLib VektoRvv.RvvModel.
Local Open Scope Z_scope.
Lemma neon_unroll8_group0 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (0) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 48 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 48 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+8) 0 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+7) p zp (4*0+j) A ltac:(lia)) as HS7.
   replace ((d+7)+1) with (d+8) in HS7 by ring;rewrite HS7.
   pose proof(acc_one_step (d+6) p zp (4*0+j) A ltac:(lia)) as HS6.
   replace ((d+6)+1) with (d+7) in HS6 by ring;rewrite HS6.
   pose proof(acc_one_step (d+5) p zp (4*0+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*0+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*0+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*0+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*0+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*0+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   pose proof(byte_weight_pair p (d+6) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL6 HH6].
   replace ((d+6)+1) with (d+7) in HH6 by ring.
   rewrite HL6,HH6.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll8_group0.
Lemma neon_unroll8_group1 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (1) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 48 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 48 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+8) 1 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+7) p zp (4*1+j) A ltac:(lia)) as HS7.
   replace ((d+7)+1) with (d+8) in HS7 by ring;rewrite HS7.
   pose proof(acc_one_step (d+6) p zp (4*1+j) A ltac:(lia)) as HS6.
   replace ((d+6)+1) with (d+7) in HS6 by ring;rewrite HS6.
   pose proof(acc_one_step (d+5) p zp (4*1+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*1+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*1+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*1+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*1+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*1+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   pose proof(byte_weight_pair p (d+6) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL6 HH6].
   replace ((d+6)+1) with (d+7) in HH6 by ring.
   rewrite HL6,HH6.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll8_group1.
Lemma neon_unroll8_group2 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (2) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 56 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 56 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+8) 2 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+7) p zp (4*2+j) A ltac:(lia)) as HS7.
   replace ((d+7)+1) with (d+8) in HS7 by ring;rewrite HS7.
   pose proof(acc_one_step (d+6) p zp (4*2+j) A ltac:(lia)) as HS6.
   replace ((d+6)+1) with (d+7) in HS6 by ring;rewrite HS6.
   pose proof(acc_one_step (d+5) p zp (4*2+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*2+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*2+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*2+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*2+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*2+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   pose proof(byte_weight_pair p (d+6) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL6 HH6].
   replace ((d+6)+1) with (d+7) in HH6 by ring.
   rewrite HL6,HH6.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll8_group2.
Lemma neon_unroll8_group3 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (3) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 56 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 56 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+8) 3 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+7) p zp (4*3+j) A ltac:(lia)) as HS7.
   replace ((d+7)+1) with (d+8) in HS7 by ring;rewrite HS7.
   pose proof(acc_one_step (d+6) p zp (4*3+j) A ltac:(lia)) as HS6.
   replace ((d+6)+1) with (d+7) in HS6 by ring;rewrite HS6.
   pose proof(acc_one_step (d+5) p zp (4*3+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*3+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*3+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*3+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*3+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*3+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   pose proof(byte_weight_pair p (d+6) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL6 HH6].
   replace ((d+6)+1) with (d+7) in HH6 by ring.
   rewrite HL6,HH6.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll8_group3.
Lemma neon_unroll6_group0 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (0) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+6) 0 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+5) p zp (4*0+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*0+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*0+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*0+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*0+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*0+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll6_group0.
Lemma neon_unroll6_group1 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (1) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 32 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+6) 1 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+5) p zp (4*1+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*1+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*1+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*1+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*1+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*1+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll6_group1.
Lemma neon_unroll6_group2 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (2) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+6) 2 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+5) p zp (4*2+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*2+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*2+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*2+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*2+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*2+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll6_group2.
Lemma neon_unroll6_group3 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (3) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) (4))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 40 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+6) 3 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+5) p zp (4*3+j) A ltac:(lia)) as HS5.
   replace ((d+5)+1) with (d+6) in HS5 by ring;rewrite HS5.
   pose proof(acc_one_step (d+4) p zp (4*3+j) A ltac:(lia)) as HS4.
   replace ((d+4)+1) with (d+5) in HS4 by ring;rewrite HS4.
   pose proof(acc_one_step (d+3) p zp (4*3+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*3+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*3+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*3+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   pose proof(byte_weight_pair p (d+4) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL4 HH4].
   replace ((d+4)+1) with (d+5) in HH4 by ring.
   rewrite HL4,HH4.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll6_group3.
Lemma neon_unroll4_group0 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (0) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+4) 0 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+3) p zp (4*0+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*0+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*0+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*0+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll4_group0.
Lemma neon_unroll4_group1 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (1) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 16 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+4) 1 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+3) p zp (4*1+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*1+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*1+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*1+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll4_group1.
Lemma neon_unroll4_group2 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (2) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+4) 2 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+3) p zp (4*2+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*2+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*2+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*2+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll4_group2.
Lemma neon_unroll4_group3 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (3) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (2))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 24 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (3))=neon_acc_group (d+4) 3 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+3) p zp (4*3+j) A ltac:(lia)) as HS3.
   replace ((d+3)+1) with (d+4) in HS3 by ring;rewrite HS3.
   pose proof(acc_one_step (d+2) p zp (4*3+j) A ltac:(lia)) as HS2.
   replace ((d+2)+1) with (d+3) in HS2 by ring;rewrite HS2.
   pose proof(acc_one_step (d+1) p zp (4*3+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*3+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   pose proof(byte_weight_pair p (d+2) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL2 HH2].
   replace ((d+2)+1) with (d+3) in HH2 by ring.
   rewrite HL2,HH2.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll4_group3.
Lemma neon_unroll2_group0 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (0) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+2) 0 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+1) p zp (4*0+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*0+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*0+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll2_group0.
Lemma neon_unroll2_group1 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (1) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 0 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+2) 1 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+1) p zp (4*1+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*1+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*1+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll2_group1.
Lemma neon_unroll2_group2 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (2) (p) (zp) (A))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+2) 2 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+1) p zp (4*2+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*2+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*2+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll2_group2.
Lemma neon_unroll2_group3 : forall d p zp A,
 0<=d ->d mod 2=0 ->
 (n_vmlal_lane_s16 ((n_vmlal_lane_s16 ((neon_acc_group (d) (3) (p) (zp) (A))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vshl_n_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) (4))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (0))) ((n_vget_high_s16 ((n_vmovl_s8 ((n_vand_s8 ((n_vld1_s8 ((win_get (((8 * d ) + 8 )) (8) ((weights (p))))))) ((n_vmov_n_s8 ((-16)))))))))) ((n_vget_low_s16 ((n_vmovl_s8 ((n_vld1_s8 ((win_get (d) (8) (A))))))))) (1))=neon_acc_group (d+2) 3 p zp A.
Proof.
 intros d p zp A Hd Heven.
 unfold n_vmlal_lane_s16,n_vget_low_s16,n_vget_high_s16,n_vmovl_s8,
 n_vshl_n_s8,n_vand_s8,n_vmov_n_s8,n_vld1_s8,map1,map2,rep,lane,neon_acc_group.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   repeat first[rewrite Znth_ngen by lia|rewrite Znth_vgen by lia].
   unfold win_get;repeat rewrite Znth_sublist by lia.
   pose proof(acc_one_step (d+1) p zp (4*3+j) A ltac:(lia)) as HS1.
   replace ((d+1)+1) with (d+2) in HS1 by ring;rewrite HS1.
   pose proof(acc_one_step (d+0) p zp (4*3+j) A ltac:(lia)) as HS0.
   replace ((d+0)+1) with (d+1) in HS0 by ring;rewrite HS0.
   replace (d+0) with d by ring.
   change (w8 (-16)) with 240.
   repeat rewrite neon_low_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   repeat rewrite neon_high_mac by (first[apply acc_prefix_range|apply neon_mac_any_range|unfold rv_wadd32_16,u32;apply Z.mod_pos_bound;lia]).
   pose proof(byte_weight_pair p (d+0) (4*3+j) ltac:(lia) ltac:(rewrite Z.add_mod by lia;rewrite Heven;reflexivity)) as [HL0 HH0].
   replace ((d+0)+1) with (d+1) in HH0 by ring.
   replace (d+0) with d in HL0,HH0 by ring.
   rewrite HL0,HH0.
   repeat rewrite even_base_pair_index by assumption.
   assert(HD:16*(d/2)=8*d) by(pose proof(Z.div_mod d 2 ltac:(lia));rewrite Heven in *;nia).
   rewrite HD.
   replace (2/2) with 1 by reflexivity;replace (4/2) with 2 by reflexivity;replace (6/2) with 3 by reflexivity.
   unfold QC4W.NibbleModel.u8,VektoRvv.RvvModel.u8.
   repeat first[solve[reflexivity|ring]|progress f_equal].
Qed.
Print Assumptions neon_unroll2_group3.
