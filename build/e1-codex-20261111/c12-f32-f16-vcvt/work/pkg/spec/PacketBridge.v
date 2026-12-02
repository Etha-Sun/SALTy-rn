From Coq Require Import ZArith List Lia Reals.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C12 Require Import BlockModels KernelModel Packet.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope.
Lemma c12_packet_bridge : forall (vl:Z) (V:list Z) (T:list Z) (T_2:list Z) (T_3:list Z) (T_4:list Z) (T_5:list Z) (T_6:list Z) (T_7:list Z) (T_8:list Z) (T_9:list Z) (T_10:list Z) (T_11:list Z) (T_12:list Z) (T_13:list Z) (T_14:list Z) (i:Z) (F:list fp32),
 0<=vl -> 0<=i-vl -> i<=Zlength F -> c12_loaded i vl F V ->
 (rv_vse_u16_list (vl) ((app ((rv_vor_vv_u16_list (vl) ((app ((rv_vadd_vv_u16_list (vl) ((app ((rv_vand_vx_u16_list (vl) ((app ((rv_vnsrl_32_16_list (vl) ((rv_vreinterpret ((app ((rv_vfmadd_vf_list (vl) ((app ((rv_vfmul_vf_list (vl) ((app ((rv_vfabs_list (vl) (V))) (T_2))) ((bits32 ((fp32_of_real ((5192296858534827628530496329220096.0)%R))))))) (T_4))) ((rv_vreinterpret ((app ((rv_vmax_u32_list (vl) ((app ((rv_vand_vx_u32_list (vl) ((app ((rv_vadd_vx_i32_list (vl) ((rv_vreinterpret ((app ((rv_vfabs_list (vl) (V))) (T_2))))) (125829120))) (T_3))) (2139095040))) (T_5))) (1073741824))) (T_6))))) ((bits32 ((fp32_of_real ((7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R))))))) (T_7))))) (0))) (T_9))) (4095))) (T_11))) ((app ((rv_vand_vx_u16_list (vl) ((app ((rv_vnsrl_32_16_list (vl) ((rv_vreinterpret ((app ((rv_vfmadd_vf_list (vl) ((app ((rv_vfmul_vf_list (vl) ((app ((rv_vfabs_list (vl) (V))) (T_2))) ((bits32 ((fp32_of_real ((5192296858534827628530496329220096.0)%R))))))) (T_4))) ((rv_vreinterpret ((app ((rv_vmax_u32_list (vl) ((app ((rv_vand_vx_u32_list (vl) ((app ((rv_vadd_vx_i32_list (vl) ((rv_vreinterpret ((app ((rv_vfabs_list (vl) (V))) (T_2))))) (125829120))) (T_3))) (2139095040))) (T_5))) (1073741824))) (T_6))))) ((bits32 ((fp32_of_real ((7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R))))))) (T_7))))) (13))) (T_8))) (31744))) (T_10))))) (T_13))) ((app ((rv_vand_vx_u16_list (vl) ((app ((rv_vnsrl_32_16_list (vl) ((rv_vreinterpret (V))) (16))) (T))) (32768))) (T_12))))) (T_14)))) = c12_bmap (sublist (i-vl) i F).

Proof.
 intros.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - unfold rv_vse_u16_list. rewrite Zlength_vgen by lia.
   rewrite c12_bmap_length, Zlength_sublist by lia. lia.
 - intros j Hj. unfold rv_vse_u16_list in Hj. rewrite Zlength_vgen in Hj by lia.
   unfold c12_bmap.
   rewrite (c12_Znth_map _ _ j 0 (of32 0)) by (rewrite Zlength_sublist;lia).
   rewrite Znth_sublist by lia.
   rewrite c12_literal_hi, c12_literal_lo.
   unfold b_block.
   c12_unfold_vectors. repeat progress c12_lane_normalize.
   rewrite (c12_loaded_lane i vl F V j) by assumption || lia.
   replace (j+(i-vl)) with (j+i-vl) by ring.
   reflexivity.
Qed.
Print Assumptions c12_packet_bridge.
