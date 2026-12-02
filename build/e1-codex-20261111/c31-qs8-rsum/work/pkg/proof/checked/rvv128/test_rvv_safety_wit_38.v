From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From Qs8Rsum Require Import Model Math MemoryFacts RvvState RvvMath FastSep.
From RsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64 ListNotations.
Local Open Scope Z_scope. Local Open Scope sac.
Local Notation N := 32%Z.
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
Local Notation M := 4%Z.
Lemma proof_of_test_rvv_safety_wit_38 : test_rvv_safety_wit_38.
Proof.
 unfold test_rvv_safety_wit_38;left.
 intros params_pre output_pre input_pre batch_pre vf Init L retval_2 T T_2 retval_3 T_3 T_4 A W vl i input vlmax batch T_5 A_2 W_2 vl_2 it start input_2 vlmax_2 batch_2 T_6 retval_4 T_7 retval_5 T_8 retval_6 T_9 T_10 T_11 retval;intros.
 repeat match goal with
 | H: ?x = Z.pos ?c |- _ => is_var x;subst x
 | H: ?x = Z.neg ?c |- _ => is_var x;subst x
 | H: ?x = Z0 |- _ => is_var x;subst x
 end.
 assert(EB:batch_2=0)by lia;subst batch_2.
 rewrite !Z.sub_0_r in *.
 repeat match goal with H:Zlength ?t = ?v |- _ =>
  is_var t;let E:=fresh "Empty" in
  assert(E:t=[])by(apply rs_Zlength_zero;lia);subst t
 end.
 rewrite !app_nil_r in *.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
 fprop_apply(CharArray.full_Zlength input_pre(batch_pre+15)L);Intros.
 fprop_apply(rs_char_Forall input_pre(batch_pre+15)L);Intros.
 set(Wdr:=rv_vwadd_wv_i32_list N W_2 A_2).
 assert(HW:Zlength Wdr=N)by(unfold Wdr;apply Zlength_vwadd_wv_i32;lia).
 assert(HDr:rs_rwide L batch_pre Wdr).
 { unfold Wdr;replace batch_pre with(start+(batch_pre-start))at 1 by lia.
   apply(rs_rdrain L start(batch_pre-start)it N W_2 A_2);try assumption;lia. }
 assert(E:retval=rs_prefix L batch_pre).
 { rewrite PreH1.
   change(rs_rscalar M Wdr T_11=rs_prefix L batch_pre).
   apply rs_rscalar_result;try assumption;lia. }
 rewrite E.
 pose proof(rs_prefix_bound L batch_pre ltac:(lia)ltac:(assumption)).
 unfold rs_c004 in *;entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_rvv_safety_wit_38.
