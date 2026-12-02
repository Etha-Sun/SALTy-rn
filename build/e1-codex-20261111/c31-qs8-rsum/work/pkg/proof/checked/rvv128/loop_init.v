From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math MemoryFacts RvvState RvvMath.
From RsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.
Local Notation N := 32%Z.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
Lemma proof_of_test_rvv_entail_wit_1 : test_rvv_entail_wit_1.
Proof.
 unfold test_rvv_entail_wit_1;left.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3;intros.
 subst retval.
 assert(ET:T=[])by(apply rs_Zlength_zero;lia).
 assert(ET2:T_2=[])by(apply rs_Zlength_zero;lia).
 subst T T_2;rewrite !app_nil_r,Z.sub_diag.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply(CharArray.full_Zlength input_pre(batch_pre+15)L);Intros.
 prop_apply(rs_char_Forall input_pre(batch_pre+15)L);Intros.
 assert(ES:sublist 0(batch_pre+15)L=L)by(rewrite <-H;apply rs_sublist_all).
 rewrite ES.
 set(W0:=rv_vmv_v_x_u32_list N 0).
 set(V:=rv_vle_s8_list retval_2 L++T_3).
 set(A0:=rv_vwadd16_tu_list retval_2(rv_vmv_v_x_u16_list N 0)V).
 assert(HW:Zlength W0=N)by(unfold W0;apply Zlength_vmv_v_x;lia).
 assert(HV:Zlength V=N)by(unfold V;rewrite Zlength_app,Zlength_vle_s8 by lia;lia).
 assert(HA:Zlength A0=N).
 { unfold A0;rewrite Zlength_vwadd16_tu;apply Zlength_rv_vmv_v_x_u16_list;lia. }
 assert(HWide:rs_rwide L 0 W0)by(apply rs_rwide_zero).
 assert(HNarrow:rs_rnarrow L 0 retval_2 1 A0).
 { unfold A0,V.
   pose proof(rs_rnarrow_first L 0 N retval_2 T_3 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)H0)as E.
   rewrite rs_sublist_all in E;exact E. }
 Exists V A0 W0.
 entailer!;try lia.
 replace(batch_pre-(batch_pre-retval_2))with retval_2 by lia;exact HNarrow.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_1.
