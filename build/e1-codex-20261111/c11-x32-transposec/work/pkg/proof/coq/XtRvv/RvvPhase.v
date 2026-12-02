From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From XtRvv Require Import NeonModel GridPhase RvvState RvvFacts RvvValues.
Local Open Scope Z_scope.

Lemma xt_rvv_store_component : forall N W H Si So Pi Po vf I old nf vl r c T k off D,
 xt_rdomain N W H Si So Pi Po vf I old ->
 0<N -> 0<=r -> 1<=vl<=N -> r+vl<=H -> 0<=c<W -> 0<=k<nf ->
 off=4*(r*(Si/4)+(c-k)) -> D=c*(So/4)+r ->
 (forall q,w32(Znth q I 0)=Znth q I 0) ->
 xt_mput (xt_rpart I old W H Si So r vl c) D
 (rv_vse_u32_list vl (rv_vget_list N k (rv_ustrided_tuple nf N vl off Si I T)))=
 xt_rpart I old W H Si So r vl (c+1).
Proof.
 intros N W H Si So Pi Po vf I old nf vl r c T k off D HD HN Hr Hv Hcap Hc Hk Hoff HDest Hnorm.
 subst off D. pose proof HD as Ha. unfold xt_rdomain in Ha.
 destruct Ha as (Hw&Hh&Hsi&Hsim&Hso&Hsom&Hismod&Hosmod&Hos&Hins&Hspan&Hpi&Hpo&Himax&Homax&Hilen&Hlen&Hvsl).
 eapply xt_rpart_store;try eassumption;try reflexivity;try lia.
 - apply xt_strideok_cases;assumption.
 - apply Zlength_vse_u32;lia.
 - intros j Hj. unfold rv_vse_u32_list. rewrite Znth_vgen by lia.
   rewrite(xt_rvv_component_value N W H Si So Pi Po vf I old nf vl r (c-k) T k j HD HN Hr ltac:(lia) Hcap Hk Hj Hnorm).
   unfold xt_grid_value. f_equal. ring.
Qed.

Lemma xt_rvv_store_raw : forall N W H Si So Pi Po vf I old vl r c T off D,
 xt_rdomain N W H Si So Pi Po vf I old ->
 0<N -> 0<=r -> 1<=vl<=N -> r+vl<=H -> 0<=c<W ->
 off=4*(r*(Si/4)+c) -> D=c*(So/4)+r ->
 (forall q,w32(Znth q I 0)=Znth q I 0) ->
 xt_mput (xt_rpart I old W H Si So r vl c) D
 (rv_vse_u32_list vl (rv_ustrided_tuple 1 N vl off Si I T))=
 xt_rpart I old W H Si So r vl (c+1).
Proof.
 intros N W H Si So Pi Po vf I old vl r c T off D HD HN Hr Hv Hcap Hc Hoff HDest Hnorm.
 subst off D. pose proof HD as Ha. unfold xt_rdomain in Ha.
 destruct Ha as (Hw&Hh&Hsi&Hsim&Hso&Hsom&Hismod&Hosmod&Hos&Hins&Hspan&Hpi&Hpo&Himax&Homax&Hilen&Hlen&Hvsl).
 eapply xt_rpart_store;try eassumption;try reflexivity;try lia.
 - apply xt_strideok_cases;assumption.
 - apply Zlength_vse_u32;lia.
 - intros j Hj. unfold rv_vse_u32_list. rewrite Znth_vgen by lia.
   rewrite(xt_rvv_raw_value N W H Si So Pi Po vf I old vl r c T j HD HN Hr ltac:(lia) Hcap Hj Hnorm).
   unfold xt_grid_value. reflexivity.
Qed.
Print Assumptions xt_rvv_store_component.
Print Assumptions xt_rvv_store_raw.

From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import WordValues.
Import Snaive_C_Rules64.
Local Open Scope sac.

(* Reused from RowTactics.xt_normalized_frame. Keep the heap syntactically
   intact while deriving the word-normalization fact from its input cells. *)
Lemma xt_rvv_normalized_input_frame : forall p n I,
 UIntArray.full p n I |--
 “ forall j,w32(Znth j I 0)=Znth j I 0 ” && UIntArray.full p n I.
Proof.
 intros. apply _derivable1_andp_intros.
 - apply xt_uint_words_normalized.
 - apply derivable1_refl.
Qed.
Lemma xt_rvv_normalized_frame : forall p n I Q,
 UIntArray.full p n I ** Q |--
 “ forall j,w32(Znth j I 0)=Znth j I 0 ” && (UIntArray.full p n I ** Q).
Proof.
 intros. rewrite <- logic_equiv_coq_prop_andp_sepcon.
 apply derivable1_sepcon_mono;[apply xt_rvv_normalized_input_frame|apply derivable1_refl].
Qed.
Print Assumptions xt_rvv_normalized_frame.
