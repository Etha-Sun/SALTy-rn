From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import IntLib Mem SeparationLogic.
Import Snaive_C_Rules64.
From Qu8Rdsum Require Import BoptModel RowFacts.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma b_partial_zero : forall M base rows channels stride Init,
 b_partial M base rows channels stride 0 Init=Init.
Proof. reflexivity. Qed.
Lemma b_u64_repr : forall x,unsigned_last_nbits x 64=b_u64 x.
Proof. intros;unfold b_u64,unsigned_last_nbits;reflexivity. Qed.
Lemma b_map_const : forall (A:Type) (L:list A) (x:Z),map (fun _ => x) L=repeat x (length L).
Proof. intros A L;induction L;intros;cbn;[reflexivity|rewrite IHL;reflexivity]. Qed.
Lemma b_reg32_zero : forall M base stride col vl,
 b_reg32 M base stride col 0 vl = rv_vmv_v_x_u32_list vl 0.
Proof.
 intros;unfold b_reg32,rv_vmv_v_x_u32_list,vgen.
 change (map (fun _:nat => 0) (seq 0 (Z.to_nat vl)) = map (fun _:Z => 0) (Zseq 0 (Z.to_nat vl))).
 repeat rewrite b_map_const;rewrite length_seq,Zseq_length;reflexivity.
Qed.
Lemma b_reg16_zero : forall M base stride col start vl,
 b_reg16 M base stride col start 0 vl = rv_vmv_v_x_u16_list vl 0.
Proof.
 intros;unfold b_reg16,rv_vmv_v_x_u16_list,vgen.
 change (map (fun _:nat => 0) (seq 0 (Z.to_nat vl)) = map (fun _:Z => 0) (Zseq 0 (Z.to_nat vl))).
 repeat rewrite b_map_const;rewrite length_seq,Zseq_length;reflexivity.
Qed.
Lemma b_reg32_length : forall M base stride col done vl,0<=vl ->
 Zlength(b_reg32 M base stride col done vl)=vl.
Proof. intros;unfold b_reg32;rewrite Zlength_correct,length_map,length_seq,Z2Nat.id by lia;reflexivity. Qed.
Lemma b_reg16_length : forall M base stride col start done vl,0<=vl ->
 Zlength(b_reg16 M base stride col start done vl)=vl.
Proof. intros;unfold b_reg16;rewrite Zlength_correct,length_map,length_seq,Z2Nat.id by lia;reflexivity. Qed.
Lemma b_partial_done : forall M base rows channels stride Init,
 0<=channels -> Zlength Init=channels -> b_partial M base rows channels stride channels Init=rd_results M base rows channels stride Init.
Proof.
 intros M base rows channels stride Init Hc HL;unfold b_partial.
 pose proof(rd_results_length M base rows channels stride Init Hc) as HR.
 rewrite Zlength_correct in HL,HR.
 rewrite firstn_all2 by lia. rewrite skipn_all2 by lia. apply app_nil_r.
Qed.
Lemma b_gate_live : forall r k p q,k<r -> b_gate r k p q -> p=q.
Proof. unfold b_gate;intros;destruct H0;lia. Qed.
Print Assumptions b_partial_zero.
Print Assumptions b_u64_repr.
Print Assumptions b_reg32_zero.
Print Assumptions b_reg16_zero.
Print Assumptions b_partial_done.

Ltac c10_read_window :=
 match goal with
 | |- context [UCharArray.full ?p ?n (rd_read ?m ?p ?n)] =>
   sep_apply (rd_read_extract m p n ltac:(lia) ltac:(assumption))
 end.
Ltac c10_full_to_undef :=
 first [
  match goal with |- context [UShortArray.undef_full ?p ?n] =>
   match goal with |- context [UShortArray.full p n ?v] => sep_apply (UShortArray.full_to_undef_full p n v) end end
 |match goal with |- context [UIntArray.undef_full ?p ?n] =>
   match goal with |- context [UIntArray.full p n ?v] => sep_apply (UIntArray.full_to_undef_full p n v) end end
 |match goal with |- context [UCharArray.undef_full ?p ?n] =>
   match goal with |- context [UCharArray.full p n ?v] => sep_apply (UCharArray.full_to_undef_full p n v) end end].

Lemma b_partial_all_from_length : forall M base rows channels stride Init,
 0<=channels -> Zlength (b_partial M base rows channels stride channels Init)=channels ->
 b_partial M base rows channels stride channels Init=rd_results M base rows channels stride Init.
Proof.
 intros M base rows channels stride Init Hc Hlen.
 pose proof(rd_results_length M base rows channels stride Init Hc) as HR.
 unfold b_partial in *.
 rewrite firstn_all2 in * by (rewrite Zlength_correct in HR;lia).
 rewrite Zlength_app,HR in Hlen.
 assert (Hs:skipn (Z.to_nat channels) Init=[]).
 { apply length_zero_iff_nil. rewrite Zlength_correct in Hlen;lia. }
 rewrite Hs,app_nil_r;reflexivity.
Qed.
Print Assumptions b_partial_all_from_length.
Ltac c10_restore_window :=
 match goal with
 | |- ?P |-- rd_mem ?m =>
  match P with
  | context [UCharArray.full ?p ?n (rd_read m ?p ?n)] =>
    sep_apply (rd_read_restore m p n ltac:(lia) ltac:(assumption))
  end
 end.
Ltac c10_restore_any_window :=
 match goal with
 | |- ?P |-- ?Q =>
  match P with
  | context [UCharArray.full ?p ?n (rd_read ?m ?p ?n)] =>
    sep_apply (rd_read_restore m p n ltac:(lia) ltac:(assumption))
  end
 end.

Lemma b_inputs_window : forall M base rows channels stride col row n,
 rd_inputs M base rows channels stride -> 0<=row<rows ->
 0<=col -> col+n<=channels+8 -> rd_window M (base+col+row*stride) n.
Proof.
 intros M base rows channels stride col row n HI Hr Hcol Hn i Hi.
 replace (base+col+row*stride+i) with (rd_row_address base stride row (col+i)) by (unfold rd_row_address;ring).
 apply HI;lia.
Qed.
Lemma b_positive_multiple8 : forall n,0<n -> Z.rem n 8=0 ->8<=n.
Proof.
 intros n Hn Hr;pose proof(Z.quot_rem n 8 ltac:(lia));rewrite Hr in H;lia.
Qed.
Ltac c10_live_gates :=
 repeat match goal with H:b_gate ?r ?k ?p ?q |- _ =>
  let HL:=fresh in assert(HL:k<r)by lia;
  apply (b_gate_live r k p q HL) in H
 end.
Print Assumptions b_inputs_window.
Print Assumptions b_positive_multiple8.
Lemma b_positive_multiple8_mod : forall n,0<n -> Z.modulo n 8=0 ->8<=n.
Proof. intros n Hn Hr;pose proof(Z.div_mod n 8 ltac:(lia));rewrite Hr in H;lia. Qed.
Print Assumptions b_positive_multiple8_mod.

Lemma b_uint_split3 : forall p n k vl A,
 0<=k -> 0<=vl -> k+vl<=n ->
 UIntArray.full p n A |--
 UIntArray.full p k (sublist 0 k A) **
 UIntArray.full (p+k*sizeof(UINT)) vl (sublist k (k+vl) A) **
 UIntArray.full (p+(k+vl)*sizeof(UINT)) (n-k-vl) (sublist (k+vl) n A).
Proof.
 intros p n k vl A Hk Hv Hn.
 sep_apply (UIntArray.full_split_to_full p k n A ltac:(lia)).
 sep_apply (UIntArray.full_split_to_full (p+k*StoreUIntAsElement.sizeA) vl (n-k) (sublist k n A) ltac:(lia)).
 rewrite (Zsublist_Zsublist vl n 0 k A) by lia.
 rewrite (Zsublist_Zsublist (n-k) n vl k A) by lia.
 unfold StoreUIntAsElement.sizeA.
 replace (0+k) with k by lia.
 replace (vl+k) with (k+vl) by lia.
 replace (n-k+k) with n by lia.
 replace (p+k*sizeof(UINT)+vl*sizeof(UINT)) with (p+(k+vl)*sizeof(UINT)) by ring.
 entailer!.
Qed.
Print Assumptions b_uint_split3.
