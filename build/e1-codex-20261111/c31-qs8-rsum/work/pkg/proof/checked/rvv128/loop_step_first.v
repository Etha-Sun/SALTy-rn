From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math MemoryFacts RvvState RvvMath.
From RsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.
Local Notation N := 32%Z.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
Lemma proof_of_test_rvv_entail_wit_2 : test_rvv_entail_wit_2.
Proof.
 unfold test_rvv_entail_wit_2;left.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_5 A_2 W_2 vl i input vlmax batch retval_3 T_6;intros.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 prop_apply(CharArray.full_Zlength input_pre(batch_pre+15)L);Intros.
 prop_apply(rs_char_Forall input_pre(batch_pre+15)L);Intros.
 rewrite <-H.
 assert(Eidx:input-input_pre=batch_pre-batch)by lia;rewrite Eidx.
 set(V:=rv_vle_s8_list retval_3(sublist(batch_pre-batch)(Zlength L)L)++T_6).
 set(Anew:=rv_vwadd16_tu_list retval_3 A_2 V).
 assert(HV:Zlength V=N)by(unfold V;rewrite Zlength_app,Zlength_vle_s8 by lia;lia).
 assert(HA:Zlength Anew=N)by(unfold Anew;rewrite Zlength_vwadd16_tu;lia).
 assert(Hnext:rs_rnarrow L 0 ((batch_pre-batch)+retval_3)(i+1)Anew).
 { unfold Anew,V;apply rs_rnarrow_step;try assumption;lia. }
 Exists V Anew W_2.
 entailer!;try lia.
 replace(batch_pre-(batch-retval_3))with((batch_pre-batch)+retval_3)by lia;exact Hnext.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_2.
