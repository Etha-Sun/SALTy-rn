From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized Casts LaneBridge ScalarBridge ListBridge MemoryFacts.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma c13_uchar_keep_bytes : forall p n L,
 UCharArray.full p n L |--
 “ Forall (fun x=>0<=x<=255) L ” && UCharArray.full p n L.
Proof.
 intros. apply _derivable1_andp_intros; [apply uchar_full_values | entailer!].
Qed.

Lemma c13_uchar_prefix_join : forall p k n X Y, 0<=k -> 0<=n ->
 UCharArray.full p k X ** UCharArray.full (p+k) n Y |--
 UCharArray.full p (k+n) (X++Y).
Proof.
 intros. replace (p+k) with (p+k*sizeof(UCHAR)) by (rewrite sizeof_uchar; lia).
 replace n with ((k+n)-k) at 1 by lia.
 apply UCharArray.full_merge_to_full. lia.
Qed.

(* Checked tactic normalization of the named library functions. Agnostic tails
   remain arbitrary; only indices strictly below the active VL are rewritten. *)
Ltac c13_rvv_unfold := cbv beta delta
 [rv_vse_u8_list rv_vle_u8_list rv_vmin_u8_list rv_vmax_u8_list
  rv_vnclipu_16_8_general_list rv_vreinterpret rv_vmax_s16_list
  rv_vsadd16_list rv_vnclip_32_16_general_list rv_vmadd32_list rv_vmacc32_list
  rv_vzext8_list rv_vzext16_list rv_vwaddu8_16_list rv_vmv_v_x_u32_list
  vmap1 vmap2].
Ltac c13_rvv_read := repeat first
 [rewrite app_Znth1 by (rewrite Zlength_vgen by lia; lia)
 |rewrite Znth_vgen by lia
 |rewrite Znth_sublist by lia].

Lemma c13_fused_acc : forall a b az bz ma mb sh,
 a*ma+b*mb+c13_bias az bz ma mb sh = (a-az)*ma+(b-bz)*mb+c13_round sh.
Proof. intros. unfold c13_bias. ring. Qed.
Lemma c13_equal_acc : forall a b az bz ma mb sh, ma=mb ->
 (a+b)*ma+c13_bias az bz ma mb sh = (a-az)*ma+(b-bz)*mb+c13_round sh.
Proof. intros. subst mb. unfold c13_bias. ring. Qed.

Lemma c13_u32_add_l : forall x y, u32 (u32 x+y)=u32(x+y).
Proof. intros. unfold u32. apply Z.add_mod_idemp_l. lia. Qed.
Lemma c13_u32_add_r : forall x y, u32 (x+u32 y)=u32(x+y).
Proof. intros. unfold u32. apply Z.add_mod_idemp_r. lia. Qed.
Lemma c13_u32_mul_l : forall x y, u32 (u32 x*y)=u32(x*y).
Proof. intros. unfold u32. apply Z.mul_mod_idemp_l. lia. Qed.

Lemma c13_rvv_bytes : forall acc sh oz lo hi,
 -2147483648<=acc<2147483648 -> 12<=sh<=30 -> 0<=oz<=255 ->
 0<=lo<=255 -> 0<=hi<=255 ->
 Z.min (u8 (Z.max (u8 (rv_clipu16_8
   (u16 (Z.max
     (s16 (u16 (clampZ (-32768) 32767
       (s16 (rv_clip32_16 (u32 acc) sh 2) + s16 oz)))) (s16 0))) 0 2)) (u8 lo))) (u8 hi)
 = Z.min hi (Z.max lo (Z.max 0 (Z.min 255 (acc/2^sh+oz)))).
Proof.
 intros acc sh oz lo hi Ha Hs Ho Hl Hh.
 change (s16 0) with 0. rewrite c13_rvv_finish by lia.
 unfold u8.
 rewrite (Z.mod_small (clampZ 0 255 (acc/2^sh+oz)) 256)
   by (unfold clampZ; lia).
 rewrite (Z.mod_small lo 256) by lia.
 rewrite (Z.mod_small hi 256) by lia.
 rewrite Z.mod_small by (unfold clampZ; lia).
 unfold clampZ. lia.
Qed.

Print Assumptions c13_fused_acc.
Print Assumptions c13_uchar_prefix_join.
Print Assumptions c13_uchar_keep_bytes.
Print Assumptions c13_equal_acc.
Print Assumptions c13_u32_add_l.
Print Assumptions c13_u32_add_r.
Print Assumptions c13_u32_mul_l.
Print Assumptions c13_rvv_bytes.
