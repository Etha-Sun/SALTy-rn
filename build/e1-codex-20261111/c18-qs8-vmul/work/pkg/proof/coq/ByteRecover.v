From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import BorrowWindow ByteViews.
From NeonLib Require Import NeonLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma qs8_unsigned_signed_byte : forall v,0<=v<256 ->
 unsigned_last_nbits (signed_last_nbits v 8) 8=v.
Proof. intros. rewrite unsigned_signed_revolutive by lia. apply unsigned_last_nbits_eq. exact H. Qed.
Lemma qs8_recover_bytes : forall L p,
 Forall (fun v=>0<=v<256) L ->
 CharArray.full p (Zlength L) (signed_bytes L) |-- UCharArray.full p (Zlength L) L.
Proof.
 intro L. induction L as [|a L IH];intros p H.
 - simpl. unfold signed_bytes. simpl. rewrite CharArray.full_empty,UCharArray.full_empty. entailer!.
 - inversion H;subst. replace (Zlength(a::L)) with (1+Zlength L) by (rewrite Zlength_cons;lia).
   unfold signed_bytes at 1. simpl map. rewrite char_full_cons,uchar_full_cons.
   sep_apply(store_char_cast p (signed_last_nbits a 8)). rewrite qs8_unsigned_signed_byte by assumption.
   sep_apply(IH (p+1) ltac:(assumption)). unfold signed_bytes. cancel.
Qed.
Lemma qs8_bytes_of_range : forall w n x,Forall (fun v=>0<=v<256) (bytes_of w n x).
Proof.
 intros. unfold bytes_of,ngen. apply Forall_forall. intros v H.
 apply in_map_iff in H. destruct H as [k [<- Hk]]. apply Z.mod_pos_bound. lia.
Qed.
Lemma qs8_recover_u32_store : forall p V l,
 CharArray.full p 4 (signed_bytes(n_vst1_lane_u32 V l)) |--
 UCharArray.full p 4 (n_vst1_lane_u32 V l).
Proof.
 intros. replace 4 with (Zlength(n_vst1_lane_u32 V l)) by reflexivity.
 apply qs8_recover_bytes. apply qs8_bytes_of_range.
Qed.
Lemma qs8_recover_u16_store : forall p V l,
 CharArray.full p 2 (signed_bytes(n_vst1_lane_u16 V l)) |--
 UCharArray.full p 2 (n_vst1_lane_u16 V l).
Proof.
 intros. replace 2 with (Zlength(n_vst1_lane_u16 V l)) by reflexivity.
 apply qs8_recover_bytes. apply qs8_bytes_of_range.
Qed.
Print Assumptions qs8_recover_u32_store.
Print Assumptions qs8_recover_u16_store.
