From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Local Open Scope Z_scope.
Lemma local_field_address : forall(v t f:string),
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_const(eval_addr_expr(RE_addr_of(LE_var v)))(FET_alias t))f))=
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of(LE_var v))f)).
Proof.
 intros;apply eval_addr_expr_congr;apply RE_addr_of_congr;
 apply LE_arrow_field_congr;[apply eval_addr|reflexivity].
Qed.
Lemma e1_v32_zero : forall M b s col vl,
 e1_v32 M b s col 0 vl=rv_vmv_v_x_u32_list vl 0.
Proof. reflexivity. Qed.
Lemma e1_v16_zero : forall M b s col start vl,
 e1_v16 M b s col start 0 vl=rv_vmv_v_x_u16_list vl 0.
Proof. reflexivity. Qed.
Lemma e1_prefix_length : forall M b rows s k Init,0<=k ->
 Zlength(e1_prefix M b rows s k Init)=k.
Proof. intros;unfold e1_prefix;rewrite Zlength_correct,length_map,length_seq,Z2Nat.id by lia;reflexivity. Qed.
Lemma e1_v32_length : forall M b s col count vl,0<=vl -> Zlength(e1_v32 M b s col count vl)=vl.
Proof. intros;unfold e1_v32;apply Zlength_vgen;assumption. Qed.
Lemma e1_v16_length : forall M b s col start count vl,0<=vl -> Zlength(e1_v16 M b s col start count vl)=vl.
Proof. intros;unfold e1_v16;apply Zlength_vgen;assumption. Qed.
Print Assumptions local_field_address.
Print Assumptions e1_v32_zero.
Print Assumptions e1_v16_zero.
