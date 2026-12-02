From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import NeonPacket NeonBridge NeonPayload NeonPayloadRaw.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma c12_raw_pack_length : forall X V,Zlength (c12_actual_neon_raw_pack X V)=4.
Proof. intros;unfold c12_actual_neon_raw_pack,n_vorr_u16,map2;apply Zlength_ngen;lia. Qed.
Lemma c12_raw_pack_vec16 : forall X V,c12_vec16 (c12_actual_neon_raw_pack X V).
Proof.
 intros X V;unfold c12_actual_neon_raw_pack.
 change (n_vget_low_u16 (n_vdupq_n_u16 32256)) with (repeat 32256 4).
 change (n_vget_low_u16 (n_vdupq_n_u16 32768)) with (repeat 32768 4).
 apply c12_vorr_vec16.
 - apply c12_vbsl_vec16;[apply c12_vmovn_vec16|apply c12_repeat_vec16;lia|apply c12_vadd_vec16].
 - apply c12_vand_vec16;[apply c12_vshrn_vec16|apply c12_repeat_vec16;lia].
Qed.
Lemma c12_actual_pack_raw : forall X V,c12_actual_neon_pack X V=c12_actual_neon_raw_pack X V.
Proof.
 intros X V;change (n_vst1_u16 (c12_actual_neon_raw_pack X V)=c12_actual_neon_raw_pack X V).
 apply c12_vst1_u16_id;[apply c12_raw_pack_length|apply c12_raw_pack_vec16].
Qed.
Lemma c12_bytes2 : forall v,bytes_of 16 2 v=[v mod 256;(v/256) mod 256].
Proof.
 intro v;unfold bytes_of,ngen.
 change ([(v/1) mod 256;(v/256) mod 256]=[v mod 256;(v/256) mod 256]).
 rewrite Z.div_1_r;reflexivity.
Qed.
Lemma c12_merge_short_bytes : forall v,0<=v<65536 ->merge_short (v mod 256) ((v/256) mod 256) v.
Proof.
 intros v Hv;unfold merge_short.
 change (v mod 65536=(v mod 256) mod 256+((v/256) mod 256) mod 256*256).
 rewrite !Z.mod_mod by lia.
 assert (Hq:0<=v/256<256) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
 rewrite (Z.mod_small (v/256) 256 Hq), (Z.mod_small v 65536 Hv).
 pose proof (Z.div_mod v 256 ltac:(lia));nia.
Qed.
Lemma c12_bytes2_to_short : forall p v,aligned_2 p ->0<=v<65536 ->
 UCharArray.full p 2 (bytes_of 16 2 v) |--UShortArray.full p 1 [v].
Proof.
 intros p v Hp Hv;rewrite c12_bytes2.
 unfold UCharArray.full,UShortArray.full,store_array.
 cbn [store_array_rec StoreUCharAsElement.storeA StoreUShortAsElement.storeA].
 rewrite !sizeof_uchar,!sizeof_ushort.
 unfold store_uchar,store_ushort,store_2byte,isvalidptr_char,isvalidptr_short.
 Intros. Exists (v mod 256) ((v/256) mod 256).
 entailer!;try (apply c12_merge_short_bytes;exact Hv).
 all: try solve [replace (p+0*2) with p by ring;exact Hp].
 all: repeat apply derivable1_sepcon_mono.
 all: match goal with |- store_byte ?a ?v |-- store_byte ?b ?v => replace a with b by ring;apply derivable1_refl end.
Qed.
Print Assumptions c12_actual_pack_raw.
Print Assumptions c12_bytes2_to_short.
Lemma c12_sublist_app_exact2 : forall (A B:list Z),
 sublist (Zlength A) (Zlength A+Zlength B) (A++B)=B.
Proof.
 intros A B;apply list_ext_Znth.
 - rewrite Zlength_sublist by (rewrite ?Zlength_app;pose proof (Zlength_nonneg A);pose proof (Zlength_nonneg B);lia);lia.
 - intros j Hj;rewrite Zlength_sublist in Hj by (rewrite ?Zlength_app;pose proof (Zlength_nonneg A);pose proof (Zlength_nonneg B);lia).
   rewrite Znth_sublist by (rewrite ?Zlength_app;pose proof (Zlength_nonneg A);lia).
   rewrite app_Znth2 by lia. replace (j+Zlength A-Zlength A) with j by ring;reflexivity.
Qed.
Lemma c12_chars_append_split : forall p A B,
 UCharArray.full p (Zlength A+Zlength B) (A++B) |--
 UCharArray.full p (Zlength A) A **UCharArray.full (p+Zlength A) (Zlength B) B.
Proof.
 intros p A B.
 pose proof (UCharArray.full_split_to_full p (Zlength A) (Zlength A+Zlength B) (A++B)
  ltac:(pose proof (Zlength_nonneg A);pose proof (Zlength_nonneg B);lia)) as S.
 rewrite sublist_app_exact1,c12_sublist_app_exact2 in S.
 cbn [StoreUCharAsElement.sizeA] in S;rewrite sizeof_uchar in S.
 replace (Zlength A+Zlength B-Zlength A) with (Zlength B) in S by ring.
 replace (p+Zlength A*1) with (p+Zlength A) in S by ring;exact S.
Qed.
Fixpoint c12_encode16 (L:list Z):list Z :=
 match L with []=>[] |v::T=>bytes_of 16 2 v++c12_encode16 T end.
Lemma c12_bytes2_length : forall v,Zlength (bytes_of 16 2 v)=2.
Proof. intros;unfold bytes_of;apply Zlength_ngen;lia. Qed.
Lemma c12_encode16_length : forall L,Zlength (c12_encode16 L)=2*Zlength L.
Proof.
 intro L;induction L as [|v L IH].
 - change (0=2*0);lia.
 - change (Zlength (bytes_of 16 2 v++c12_encode16 L)=2*Zlength (v::L)).
   rewrite Zlength_app,c12_bytes2_length,IH,Zlength_cons;lia.
Qed.
Lemma c12_aligned2_step : forall p,aligned_2 p ->aligned_2 (p+2).
Proof. intros p H;unfold aligned_2 in *;rewrite Z.add_mod,H by lia;reflexivity. Qed.
Lemma c12_chars_to_shorts : forall L p,aligned_2 p ->Forall (fun x=>0<=x<65536) L ->
 UCharArray.full p (2*Zlength L) (c12_encode16 L) |--UShortArray.full p (Zlength L) L.
Proof.
 intro L;induction L as [|v L IH];intros p Hp HL.
 - cbn [c12_encode16];rewrite Zlength_nil,Z.mul_0_r,UCharArray.full_empty,UShortArray.full_empty;apply derivable1_refl.
 - inversion HL as [|v' L' Hv HT];subst.
   cbn [c12_encode16].
   replace (2*Zlength (v::L)) with (Zlength (bytes_of 16 2 v)+Zlength (c12_encode16 L))
    by (rewrite c12_bytes2_length,c12_encode16_length,Zlength_cons;lia).
   sep_apply (c12_chars_append_split p (bytes_of 16 2 v) (c12_encode16 L)).
   rewrite c12_bytes2_length,c12_encode16_length.
   sep_apply (c12_bytes2_to_short p v Hp Hv).
   sep_apply (IH (p+2) (c12_aligned2_step p Hp) HT).
   pose proof (UShortArray.full_merge_to_full p 1 (1+Zlength L) [v] L
    ltac:(pose proof (Zlength_nonneg L);lia)) as M.
   cbn [StoreUShortAsElement.sizeA] in M;rewrite sizeof_ushort in M.
   replace (p+1*2) with (p+2) in M by ring.
   replace (1+Zlength L-1) with (Zlength L) in M by ring.
   sep_apply M. rewrite Zlength_cons;cbn [app].
   replace (1+Zlength L) with (Zlength L+1) by ring;apply derivable1_refl.
Qed.
Print Assumptions c12_chars_to_shorts.
