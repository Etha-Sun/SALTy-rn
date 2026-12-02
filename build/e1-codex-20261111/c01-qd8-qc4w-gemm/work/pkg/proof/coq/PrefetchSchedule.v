From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
(* Exact Bopt double-buffer schedule, relative to a panel's weight start.
   These are loop-invariant arithmetic facts, not a C body proof. *)
Definition loaded_pair K k := Z.min (k/2) ((K-2)/2).
Definition weight_cursor K k := 16*Z.min (k/2+1) (K/2).
Lemma pair_div_step : forall k,(k+2)/2=k/2+1.
Proof. intro k;replace (k+2) with (k+1*2) by ring;rewrite Z.div_add by lia;ring. Qed.
Lemma loaded_pair_entry : forall K,2<=K ->loaded_pair K 0=0.
Proof. intros K HK;unfold loaded_pair;cbn;rewrite Z.min_l;[reflexivity|apply Z.div_pos;lia]. Qed.
Lemma cursor_entry : forall K,2<=K ->weight_cursor K 0=16.
Proof. intros K HK;unfold weight_cursor;cbn;rewrite Z.min_l;[reflexivity|apply Z.div_le_lower_bound;lia]. Qed.
Lemma prefetch_step : forall K k,
 2<=K ->K mod 2=0 ->0<=k<K ->k mod 2=0 ->
 loaded_pair K k=k/2 /\
 (k+2<K ->loaded_pair K (k+2)=loaded_pair K k+1 /\
             weight_cursor K (k+2)=weight_cursor K k+16) /\
 (K<=k+2 ->loaded_pair K (k+2)=loaded_pair K k /\
             weight_cursor K (k+2)=weight_cursor K k).
Proof.
 intros K k HK EK Hk Ek.
 pose proof (Z.div_mod K 2 ltac:(lia)) as DK.
 pose proof (Z.div_mod k 2 ltac:(lia)) as Dk.
 assert (D:(K-2)/2=K/2-1).
 { replace (K-2) with (K+(-1)*2) by ring;rewrite Z.div_add by lia;ring. }
 unfold loaded_pair,weight_cursor. rewrite D,pair_div_step.
 assert (E:Z.min (k/2) (K/2-1)=k/2) by (apply Z.min_l;lia).
 rewrite E;split;[reflexivity|];split;intro H.
 - rewrite !Z.min_l by lia;split;lia.
 - rewrite !Z.min_r by lia;split;lia.
Qed.
Lemma cursor_within_weights : forall K k,
 2<=K ->0<=k<=K ->16<=weight_cursor K k<=8*K.
Proof.
 intros K k HK Hk. unfold weight_cursor.
 pose proof (Z.div_pos k 2 ltac:(lia) ltac:(lia)).
 assert (1<=K/2) by (apply Z.div_le_lower_bound;lia).
 pose proof (Z.div_mod K 2 ltac:(lia)).
 pose proof (Z.mod_pos_bound K 2 ltac:(lia)).
 destruct (Z.min_spec (k/2+1) (K/2)) as [[Hle E]|[Hle E]];rewrite E;lia.
Qed.
Print Assumptions prefetch_step.
Print Assumptions cursor_within_weights.
