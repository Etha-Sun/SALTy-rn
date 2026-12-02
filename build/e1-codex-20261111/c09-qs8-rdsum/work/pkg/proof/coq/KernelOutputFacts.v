From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts RvvLane.
Local Open Scope Z_scope.
Definition e1_block M b rows s k vl Init :=
 vgen vl (fun j=>Znth(k+j)Init 0+e1_sum_rows M b s(k+j)(Z.to_nat rows)).
Lemma e1_prefix_nth : forall M b rows s k Init j,0<=j<k ->
 Znth j(e1_prefix M b rows s k Init)0=Znth j Init 0+e1_sum_rows M b s j(Z.to_nat rows).
Proof.
 intros M b rows s k Init j Hj;unfold e1_prefix;unfold Znth at 1.
 set(f:=fun t:nat=>Znth(Z.of_nat t)Init 0+e1_sum_rows M b s(Z.of_nat t)(Z.to_nat rows)).
 assert(Hl:(Z.to_nat j<length(map f(seq 0(Z.to_nat k))))%nat)by(rewrite length_map,length_seq;lia).
 rewrite(nth_indep _ 0 (f 0%nat) Hl).
 rewrite(map_nth f (seq 0(Z.to_nat k)) 0%nat (Z.to_nat j)).
 rewrite seq_nth by lia.
 unfold f;rewrite !Nat.add_0_l;rewrite Z2Nat.id by lia;reflexivity.
Qed.
Lemma e1_prefix_append : forall M b rows s k vl Init,0<=k ->0<=vl ->
 e1_prefix M b rows s(k+vl)Init=e1_prefix M b rows s k Init++e1_block M b rows s k vl Init.
Proof.
 intros M b rows s k vl Init Hk Hvl;apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite Zlength_app,!e1_prefix_length by lia.
   unfold e1_block;rewrite Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite e1_prefix_length in Hj by lia.
   destruct(Z_lt_dec j k).
   + rewrite app_Znth1 by(rewrite e1_prefix_length by lia;lia).
     rewrite !e1_prefix_nth by lia;reflexivity.
   + rewrite app_Znth2 by(rewrite e1_prefix_length by lia;lia).
     rewrite e1_prefix_nth by lia;rewrite e1_prefix_length by lia.
     unfold e1_block;rewrite Znth_vgen by lia.
     replace(k+(j-k))with j by lia;reflexivity.
Qed.
Lemma e1_range_as_sum : forall M b s col n,
 e1_range M b s col 0 n=e1_sum_rows M b s col(Z.to_nat n).
Proof. intros;unfold e1_range;replace(b+0*s)with b by ring;reflexivity. Qed.
Lemma e1_result_bounds : forall M b rows ch s Init col,
 0<=rows ->Zlength Init=ch ->e1_C005 rows Init ->e1_inputs M b rows ch s ->0<=col<ch ->
 (forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 -2147483648<=Znth col Init 0+e1_sum_rows M b s col(Z.to_nat rows)<=2147483647.
Proof.
 intros M b rows ch s Init col Hr Hlen HC Hin Hcol HB.
 unfold e1_C005 in HC;destruct HC as[_ HC];rewrite Forall_forall in HC.
 assert(Hget:-2147483648<=Znth col Init 0-128*rows /\ Znth col Init 0+127*rows<=2147483647).
 { apply HC;unfold Znth;apply nth_In;rewrite Zlength_correct in Hlen;lia. }
 pose proof(e1_sum_rows_bound (Z.to_nat rows) M b s col (-128) 127)as E.
 rewrite Z2Nat.id in E by lia.
 assert(HS:-128*rows<=e1_sum_rows M b s col(Z.to_nat rows)<=127*rows).
 { apply E;intros i Hi;apply HB;apply Hin;lia. }
 lia.
Qed.
Lemma e1_add_decode : forall a total,-2147483648<=a+total<=2147483647 ->
 s32(rv_add32(u32 a)(u32 total))=a+total.
Proof. intros;unfold rv_add32,u32;rewrite Zplus_mod_idemp_l,Zplus_mod_idemp_r;apply read_output_exact;assumption. Qed.
Print Assumptions e1_prefix_append.
Print Assumptions e1_result_bounds.
Print Assumptions e1_add_decode.

Lemma e1_suffix_sublist : forall (Init:list Z) k vl ch,0<=k ->0<=vl ->k+vl<=ch ->Zlength Init=ch ->
 sublist vl(ch-k)(sublist k ch Init)=sublist(k+vl)ch Init.
Proof.
 intros Init k vl ch Hk Hvl Hbound Hlen;apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_sublist by(rewrite ?Zlength_sublist by lia;lia);lia.
 - intros j Hj;rewrite Zlength_sublist in Hj by(rewrite Zlength_sublist by lia;lia).
   rewrite !Znth_sublist by lia;f_equal;lia.
Qed.
Lemma e1_block_store : forall M b rows ch s Init k vl TA TB TC,
 0<=rows ->0<=vl ->0<=k ->k+vl<=ch ->Zlength Init=ch ->e1_C005 rows Init ->
 e1_inputs M b rows ch s ->(forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 rv_vse_s32_list vl(app(rv_vadd_vv_u32_list vl(app(rv_vle_s32_list vl(sublist k ch Init))TA)(app(e1_v32 M b s k rows vl)TB))TC)=e1_block M b rows s k vl Init.
Proof.
 intros M b rows ch s Init k vl TA TB TC Hr Hvl Hk Hbound Hlen HC Hin HB.
 unfold rv_vse_s32_list,rv_vadd_vv_u32_list,vmap2,rv_vle_s32_list,e1_v32,e1_block.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia.
   rewrite !app_Znth1 by(rewrite Zlength_vgen by lia;lia).
   rewrite !Znth_vgen by lia.
   rewrite !app_Znth1 by(rewrite Zlength_vgen by lia;lia).
   rewrite !Znth_vgen by lia.
   rewrite Znth_sublist by lia.
   replace(j+k)with(k+j)by lia.
   rewrite e1_range_as_sum.
   apply e1_add_decode.
   apply(e1_result_bounds M b rows ch s Init(k+j));try assumption;lia.
Qed.
Print Assumptions e1_block_store.
