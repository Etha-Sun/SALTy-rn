From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math MemoryFacts RvvState RvvMath FastSep.
From RsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.
Local Notation N := 32%Z.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
Lemma proof_of_test_rvv_entail_wit_4_1 : test_rvv_entail_wit_4_1.
Proof.
 unfold test_rvv_entail_wit_4_1;left.
 intros params_pre output_pre input_pre batch_pre vf Init L retval T T_2 retval_2 T_3 T_4 A W vl i input vlmax batch T_5 A_2 W_2 vl_2 it start input_2 vlmax_2 batch_2 retval_3 T_6 T_7 T_8;intros.
 assert(EW:T_7=[])by(apply rs_Zlength_zero;lia).
 assert(EZ:T_8=[])by(apply rs_Zlength_zero;lia).
 subst T_7 T_8;rewrite !app_nil_r.
 assert(EVL:vlmax_2=N)by lia;rewrite EVL in *.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 fprop_apply(CharArray.full_Zlength input_pre(batch_pre+15)L);Intros.
 fprop_apply(rs_char_Forall input_pre(batch_pre+15)L);Intros.
 rewrite <-H.
 assert(Eidx:input_2-input_pre=batch_pre-batch_2)by lia;rewrite Eidx.
 set(V:=rv_vle_s8_list retval_3(sublist(batch_pre-batch_2)(Zlength L)L)++T_6).
 set(Anew:=rv_vwadd16_tu_list retval_3(rv_vmv_v_x_u16_list N 0)V).
 set(Wnew:=rv_vwadd_wv_i32_list N W_2 A_2).
 assert(HV:Zlength V=N)by(unfold V;rewrite Zlength_app,Zlength_vle_s8 by lia;lia).
 assert(HA:Zlength Anew=N)by(unfold Anew;rewrite Zlength_vwadd16_tu;apply Zlength_rv_vmv_v_x_u16_list;lia).
 assert(HW:Zlength Wnew=N)by(unfold Wnew;apply Zlength_vwadd_wv_i32;lia).
 assert(HWide:rs_rwide L(batch_pre-batch_2)Wnew).
 { unfold Wnew.
   all: replace(batch_pre-batch_2)with(start+(batch_pre-batch_2-start))at 1 by lia.
   apply(rs_rdrain L start(batch_pre-batch_2-start)it N W_2 A_2);try assumption;lia. }
 assert(HNarrow:rs_rnarrow L(batch_pre-batch_2)retval_3 1 Anew).
 { unfold Anew,V;apply rs_rnarrow_first;try assumption;lia. }
 Exists(batch_pre-batch_2)V Anew Wnew.
 andp_assoc_change.
 repeat lazymatch goal with
 | |- _ |-- “ _ ” && _ => apply coq_prop_andp_right;
 [|solve[assumption|reflexivity|lia|(replace(batch_pre-(batch_2-retval_3)-(batch_pre-batch_2))with retval_3 by lia;exact HNarrow)]]
 end.
 try solve[apply derivable1_refl].
 all: sepcon_assoc_change;cancel.
Qed.
Print Assumptions proof_of_test_rvv_entail_wit_4_1.
