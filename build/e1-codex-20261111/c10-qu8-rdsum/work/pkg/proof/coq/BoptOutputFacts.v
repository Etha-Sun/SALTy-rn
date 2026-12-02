From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From Qu8Rdsum Require Import BoptModel RowFacts.
From VektoRvv Require Import RvvModel.
From BoptVCs Require Import BoptFacts BoptVectorFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma b_results_nth : forall M base rows channels stride Init j,0<=j<channels ->
 Znth j (rd_results M base rows channels stride Init) 0=
 rs_u32(Znth j Init 0+rd_column M base rows stride j).
Proof. intros;unfold rd_results;exact(b_nth_map_seq (fun j=>rs_u32(Znth j Init 0+rd_column M base rows stride j)) channels j H). Qed.
Lemma b_partial_length : forall M base rows channels stride done Init,
 0<=done<=channels ->Zlength Init=channels ->
 Zlength(b_partial M base rows channels stride done Init)=channels.
Proof.
 intros M base rows channels stride done Init HD HL.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia)) as HR.
 unfold b_partial;rewrite Zlength_correct,length_app,firstn_length,skipn_length.
 rewrite !Zlength_correct in HL,HR.
 rewrite Nat.min_l by lia;lia.
Qed.
Lemma b_partial_before : forall M base rows channels stride done Init j,
 0<=done<=channels ->0<=j<done ->
 Znth j (b_partial M base rows channels stride done Init) 0=
 Znth j (rd_results M base rows channels stride Init) 0.
Proof.
 intros M base rows channels stride done Init j HD HJ.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia)) as HR.
 unfold b_partial.
 rewrite app_Znth1 by (rewrite Zlength_correct,firstn_length;rewrite Zlength_correct in HR;rewrite Nat.min_l by lia;rewrite Z2Nat.id by lia;lia).
 unfold Znth;rewrite nth_firstn by lia;reflexivity.
Qed.
Lemma b_partial_after : forall M base rows channels stride done Init j,
 0<=done<=channels ->done<=j ->
 Znth j (b_partial M base rows channels stride done Init) 0=Znth j Init 0.
Proof.
 intros M base rows channels stride done Init j HD HJ.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia)) as HR.
 assert(HF:Zlength(firstn (Z.to_nat done)(rd_results M base rows channels stride Init))=done).
 { rewrite Zlength_correct,firstn_length;rewrite Zlength_correct in HR;rewrite Nat.min_l by lia;rewrite Z2Nat.id by lia;reflexivity. }
 unfold b_partial;rewrite app_Znth2 by lia;rewrite HF.
 unfold Znth;rewrite nth_skipn.
 replace (Z.to_nat done+Z.to_nat(j-done))%nat with(Z.to_nat j) by lia;reflexivity.
Qed.
Lemma b_output_vector : forall M base rows channels stride col vl Init TA TB TC,
 0<=col ->0<=vl ->col+vl<=channels ->
 rv_vse_u32_list vl
  (rv_vadd_vv_u32_list vl
    (rv_vle_u32_list vl (sublist 0 vl (sublist col (col+vl)
       (b_partial M base rows channels stride col Init)))++TA)
    (b_reg32 M base stride col rows vl++TB)++TC)=
 sublist col (col+vl)(rd_results M base rows channels stride Init).
Proof.
 intros M base rows channels stride col vl Init TA TB TC HC HV HE.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia)) as HRes.
 apply b_list_ext.
 - rewrite Zlength_vse_u32,Zlength_sublist by lia;lia.
 - intros j HJ;rewrite Zlength_vse_u32 in HJ by lia.
   unfold rv_vse_u32_list,rv_vadd_vv_u32_list,rv_vle_u32_list,vmap2.
   rewrite Znth_vgen by lia.
   rewrite app_Znth1 by(rewrite Zlength_vgen by lia;lia).
   rewrite Znth_vgen by lia.
   rewrite app_Znth1 by(rewrite Zlength_vgen by lia;lia).
   rewrite Znth_vgen by lia.
   rewrite Znth_sublist0 by lia.
   rewrite Znth_sublist by lia.
   rewrite b_partial_after by lia.
   rewrite app_Znth1 by(rewrite b_reg32_length by lia;lia).
   rewrite b_reg32_nth by lia.
   rewrite Znth_sublist by lia.
   rewrite b_results_nth by lia.
   unfold rv_add32,u32.
   change(rs_u32(Znth (j+col) Init 0+rs_u32(rd_column M base rows stride(col+j)))=rs_u32(Znth (j+col) Init 0+rd_column M base rows stride(j+col))).
   rewrite rs_u32_add_r;replace(col+j) with(j+col) by ring;reflexivity.
Qed.
Print Assumptions b_partial_length.
Print Assumptions b_partial_before.
Print Assumptions b_partial_after.
Print Assumptions b_output_vector.
Lemma b_partial_splice : forall M base rows channels stride col vl Init,
 0<=col ->0<=vl ->col+vl<=channels ->Zlength Init=channels ->
 sublist 0 col (b_partial M base rows channels stride col Init) ++
 sublist col (col+vl)(rd_results M base rows channels stride Init) ++
 sublist (col+vl) channels(b_partial M base rows channels stride col Init)=
 b_partial M base rows channels stride (col+vl) Init.
Proof.
 intros M base rows channels stride col vl Init HC HV HE HI.
 pose proof(b_partial_length M base rows channels stride col Init ltac:(lia) HI) as HP.
 pose proof(rd_results_length M base rows channels stride Init ltac:(lia)) as HR.
 assert(HL0:Zlength(sublist 0 col(b_partial M base rows channels stride col Init))=col) by(rewrite Zlength_sublist by lia;lia).
 assert(HL1:Zlength(sublist col (col+vl)(rd_results M base rows channels stride Init))=vl) by(rewrite Zlength_sublist by lia;lia).
 assert(HL2:Zlength(sublist(col+vl)channels(b_partial M base rows channels stride col Init))=channels-col-vl) by(rewrite Zlength_sublist by lia;lia).
 apply b_list_ext.
 - rewrite !Zlength_app,HL0,HL1,HL2,b_partial_length by lia;lia.
 - intros j HJ;rewrite !Zlength_app,HL0,HL1,HL2 in HJ.
   destruct(Z_lt_ge_dec j col) as[Hbefore|Hafter].
   + rewrite app_Znth1 by lia.
     rewrite Znth_sublist0 by lia.
     rewrite !b_partial_before by lia;reflexivity.
   + rewrite app_Znth2 by lia;rewrite HL0.
     destruct(Z_lt_ge_dec j(col+vl)) as[Hmid|Hend].
     * rewrite app_Znth1 by lia.
       rewrite Znth_sublist by lia.
       replace(j-col+col) with j by ring.
       rewrite b_partial_before by lia;reflexivity.
     * rewrite app_Znth2 by lia;rewrite HL1.
       rewrite Znth_sublist by lia.
       replace(j-col-vl+(col+vl)) with j by ring.
       rewrite !b_partial_after by lia;reflexivity.
Qed.
Print Assumptions b_partial_splice.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Lemma b_uint_join3 : forall p col vl n A B C,
 0<=col ->0<=vl ->col+vl<=n ->
 UIntArray.full p col A **
 UIntArray.full(p+col*sizeof(UINT))vl B **
 UIntArray.full(p+(col+vl)*sizeof(UINT))(n-col-vl) C |--
 UIntArray.full p n (A++B++C).
Proof.
 intros.
 change (UIntArray.full p col A **
 UIntArray.full(p+col*StoreUIntAsElement.sizeA)vl B **
 UIntArray.full(p+(col+vl)*StoreUIntAsElement.sizeA)(n-col-vl) C |--
 UIntArray.full p n (A++B++C)).
 replace(p+(col+vl)*StoreUIntAsElement.sizeA) with(p+col*StoreUIntAsElement.sizeA+vl*StoreUIntAsElement.sizeA) by ring.
 cbv delta [StoreUIntAsElement.sizeA] in *.
 sep_apply(UIntArray.full_merge_to_full (p+col*sizeof(UINT)) vl (n-col) B C ltac:(lia)).
 sep_apply(UIntArray.full_merge_to_full p col n A (B++C) ltac:(lia)).
 apply derivable1_refl.
Qed.
Print Assumptions b_uint_join3.
