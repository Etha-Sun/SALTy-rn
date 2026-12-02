From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized Casts LaneBridge ScalarBridge ListBridge.
From C13Functional Require Import RvvFunctional.
Local Open Scope Z_scope.
Lemma c13_rvv_equal_block : forall n k vl N Az Bz Ma Mb Sh Oz Lo Hi
 (A B T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12:list Z),
 0<=k -> 0<vl -> k+vl<=n -> vl<=N ->
 Zlength A=n+7 -> Zlength B=n+7 ->
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 c13_params Az Bz Ma Mb Sh Oz Lo Hi -> Ma=Mb ->
 c13_values k Az Bz Ma Mb Sh Oz Lo Hi A B ++ (rv_vse_u8_list (vl) ((app ((rv_vmin_u8_list (vl) ((app ((rv_vmax_u8_list (vl) ((app ((rv_vnclipu_16_8_general_list (vl) ((rv_vreinterpret ((app ((rv_vmax_s16_list (vl) ((app ((rv_vsadd16_list (vl) ((app ((rv_vnclip_32_16_general_list (vl) ((app ((rv_vmadd32_list (vl) ((rv_vreinterpret ((app ((rv_vzext16_list (vl) ((app ((rv_vwaddu8_16_list (vl) ((app ((rv_vle_u8_list (vl) ((sublist (k) ((n + 7 )) (A))))) (T_2))) ((app ((rv_vle_u8_list (vl) ((sublist (k) ((n + 7 )) (B))))) (T_3))))) (T_4))))) (T_5))))) ((rv_vmv_v_x_u32_list (N) ((c13_bias Az Bz Ma Mb Sh)))) (Ma))) (T_6))) (Sh) (2))) (T_7))) (Oz))) (T_8))) (0))) (T_9))))) (0) (2))) (T_10))) (Lo))) (T_11))) (Hi))) (T_12)))) =
 c13_values (k+vl) Az Bz Ma Mb Sh Oz Lo Hi A B.
Proof.
 intros n k vl N Az Bz Ma Mb Sh Oz Lo Hi A B T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12
 Hk Hv Hn HN HA HB HAb HBb Hp Hm.
 unfold c13_params in Hp. destruct Hp as [Haz [Hbz [Hma [Hmb [Hsh [Hoz [Hlo Hhi]]]]]]].
 apply c13_list_ext.
 - rewrite Zlength_app, !c13_values_length by lia.
   rewrite Zlength_vse_u8 by lia. lia.
 - intros j Hj. rewrite Zlength_app, c13_values_length, Zlength_vse_u8 in Hj by lia.
   destruct (Z_lt_ge_dec j k) as [Hjk|Hjk].
   + rewrite app_Znth1 by (rewrite c13_values_length by lia; lia).
     rewrite !c13_values_lane by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite c13_values_length by lia; lia).
     rewrite c13_values_length by lia. rewrite c13_values_lane by lia.
     c13_rvv_unfold. c13_rvv_read.
     assert (Ha:0<=Znth j A 0<=255) by (apply c13_bytes_lane; auto; lia).
     assert (Hb:0<=Znth j B 0<=255) by (apply c13_bytes_lane; auto; lia).
     replace (j-k+k) with j by lia.
     unfold c13_lane.
     assert (Ea:u8 (Znth j A 0)=Znth j A 0) by (unfold u8; apply Z.mod_small; lia).
     assert (Eb:u8 (Znth j B 0)=Znth j B 0) by (unfold u8; apply Z.mod_small; lia).
     rewrite Ea,Eb.
     assert (Es:u16 (u16 (Znth j A 0+Znth j B 0))=Znth j A 0+Znth j B 0).
     { unfold u16. rewrite Z.mod_mod by lia. apply Z.mod_small; lia. }
     rewrite Es, c13_u32_add_r.
     rewrite (c13_equal_acc (Znth j A 0) (Znth j B 0) Az Bz Ma Mb Sh Hm).
     rewrite c13_rvv_bytes by (try apply c13_acc_round_bound; lia).
     reflexivity.
Qed.
Print Assumptions c13_rvv_equal_block.

Lemma c13_rvv_general_block : forall n k vl N Az Bz Ma Mb Sh Oz Lo Hi
 (A B T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12 T_13:list Z),
 0<=k -> 0<vl -> k+vl<=n -> vl<=N ->
 Zlength A=n+7 -> Zlength B=n+7 ->
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 c13_params Az Bz Ma Mb Sh Oz Lo Hi ->
 c13_values k Az Bz Ma Mb Sh Oz Lo Hi A B ++ (rv_vse_u8_list (vl) ((app ((rv_vmin_u8_list (vl) ((app ((rv_vmax_u8_list (vl) ((app ((rv_vnclipu_16_8_general_list (vl) ((rv_vreinterpret ((app ((rv_vmax_s16_list (vl) ((app ((rv_vsadd16_list (vl) ((app ((rv_vnclip_32_16_general_list (vl) ((app ((rv_vmacc32_list (vl) ((app ((rv_vmadd32_list (vl) ((rv_vreinterpret ((app ((rv_vzext8_list (vl) ((app ((rv_vle_u8_list (vl) ((sublist (k) ((n + 7 )) (A))))) (T_2))))) (T_4))))) ((rv_vmv_v_x_u32_list (N) ((c13_bias Az Bz Ma Mb Sh)))) (Ma))) (T_5))) ((rv_vreinterpret ((app ((rv_vzext8_list (vl) ((app ((rv_vle_u8_list (vl) ((sublist (k) ((n + 7 )) (B))))) (T_3))))) (T_6))))) (Mb))) (T_7))) (Sh) (2))) (T_8))) (Oz))) (T_9))) (0))) (T_10))))) (0) (2))) (T_11))) (Lo))) (T_12))) (Hi))) (T_13)))) =
 c13_values (k+vl) Az Bz Ma Mb Sh Oz Lo Hi A B.
Proof.
 intros n k vl N Az Bz Ma Mb Sh Oz Lo Hi A B T_2 T_3 T_4 T_5 T_6 T_7 T_8 T_9 T_10 T_11 T_12 T_13
 Hk Hv Hn HN HA HB HAb HBb Hp.
 unfold c13_params in Hp. destruct Hp as [Haz [Hbz [Hma [Hmb [Hsh [Hoz [Hlo Hhi]]]]]]].
 apply c13_list_ext.
 - rewrite Zlength_app, !c13_values_length by lia.
   rewrite Zlength_vse_u8 by lia. lia.
 - intros j Hj. rewrite Zlength_app, c13_values_length, Zlength_vse_u8 in Hj by lia.
   destruct (Z_lt_ge_dec j k) as [Hjk|Hjk].
   + rewrite app_Znth1 by (rewrite c13_values_length by lia; lia).
     rewrite !c13_values_lane by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite c13_values_length by lia; lia).
     rewrite c13_values_length by lia. rewrite c13_values_lane by lia.
     c13_rvv_unfold. c13_rvv_read.
     assert (Ha:0<=Znth j A 0<=255) by (apply c13_bytes_lane; auto; lia).
     assert (Hb:0<=Znth j B 0<=255) by (apply c13_bytes_lane; auto; lia).
     replace (j-k+k) with j by lia.
     unfold c13_lane.
     assert (Ea:u8 (Znth j A 0)=Znth j A 0) by (unfold u8; apply Z.mod_small; lia).
     assert (Eb:u8 (Znth j B 0)=Znth j B 0) by (unfold u8; apply Z.mod_small; lia).
     rewrite Ea,Eb.
     rewrite c13_u32_add_r, c13_u32_add_l.
     replace (Znth j A 0*Ma+c13_bias Az Bz Ma Mb Sh+Mb*Znth j B 0)
       with (Znth j A 0*Ma+Znth j B 0*Mb+c13_bias Az Bz Ma Mb Sh) by ring.
     rewrite c13_fused_acc.
     rewrite c13_rvv_bytes by (try apply c13_acc_round_bound; lia).
     reflexivity.
Qed.
Print Assumptions c13_rvv_general_block.
