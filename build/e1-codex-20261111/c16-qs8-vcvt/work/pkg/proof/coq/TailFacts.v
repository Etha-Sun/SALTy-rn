From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From compcert.lib Require Import Coqlib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel CvtModel Arithmetic NeonArithmetic ListFacts ByteBridge.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.

Definition byte_patterns (Y:list Z) := Forall (fun x=>0<=x<256) Y.

Lemma digit_mod : forall W d k, 0<d -> 0<k ->
 ((W mod (d*256*k))/d) mod 256 = (W/d) mod 256.
Proof.
 intros W d k Hd Hk.
 assert (HW:W=W mod(d*256*k)+(W/(d*256*k)*256*k)*d).
 { pose proof(Z.div_mod W (d*256*k) ltac:(nia)). nia. }
 assert (HE:W/d=(W mod(d*256*k))/d+W/(d*256*k)*256*k).
 { rewrite HW at 1. rewrite Z.div_add by lia. reflexivity. }
 rewrite HE. replace (W/(d*256*k)*256*k) with ((W/(d*256*k)*k)*256) by ring.
 rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma digit32_mod : forall W j, 0<=j<4 ->
 ((W mod 4294967296)/2^(8*j)) mod 256 = (W/2^(8*j)) mod 256.
Proof.
 intros W j Hj. assert(j=0\/j=1\/j=2\/j=3) by lia.
 destruct H as [E|[E|[E|E]]]; subst j.
 - exact(digit_mod W 1 16777216 ltac:(lia) ltac:(lia)).
 - exact(digit_mod W 256 65536 ltac:(lia) ltac:(lia)).
 - exact(digit_mod W 65536 256 ltac:(lia) ltac:(lia)).
 - exact(digit_mod W 16777216 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma digit16_mod : forall W j, 0<=j<2 ->
 ((W mod 65536)/2^(8*j)) mod 256 = (W/2^(8*j)) mod 256.
Proof.
 intros W j Hj. assert(j=0\/j=1) by lia. destruct H as [E|E]; subst j.
 - exact(digit_mod W 1 256 ltac:(lia) ltac:(lia)).
 - exact(digit_mod W 256 1 ltac:(lia) ltac:(lia)).
Qed.

Lemma tail32_raw : forall Y, Zlength Y=8 -> byte_patterns Y ->
 n_vst1_lane_u32 (n_vreinterpret_u32_s8 Y) 0 = sublist 0 4 Y.
Proof.
 intros Y HL HF. apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_lane_u32,bytes_of. rewrite Zlength_ngen by lia.
   rewrite Zlength_sublist by lia. lia.
 - intros j Hj. unfold n_vst1_lane_u32,bytes_of in Hj.
   rewrite Zlength_ngen in Hj by lia.
   unfold n_vst1_lane_u32,bytes_of,n_vreinterpret_u32_s8,regcast,regsplit,NeonLib.lane.
   rewrite !Znth_ngen by lia.
   repeat rewrite Z.div_1_r.
   change (((regbits 8 Y mod 4294967296)/2^(8*j)) mod 256=Znth j (sublist 0 4 Y) 0).
   rewrite digit32_mod by lia. rewrite Znth_sublist0 by lia.
   symmetry. apply regbits_lane; try lia. exact HF.
Qed.
Lemma tail16_raw : forall Y, Zlength Y=8 -> byte_patterns Y ->
 n_vst1_lane_u16 (n_vreinterpret_u16_s8 Y) 0 = sublist 0 2 Y.
Proof.
 intros Y HL HF. apply(proj2(list_eq_ext _ _ 0)). split.
 - unfold n_vst1_lane_u16,bytes_of. rewrite Zlength_ngen by lia.
   rewrite Zlength_sublist by lia. lia.
 - intros j Hj. unfold n_vst1_lane_u16,bytes_of in Hj.
   rewrite Zlength_ngen in Hj by lia.
   unfold n_vst1_lane_u16,bytes_of,n_vreinterpret_u16_s8,regcast,regsplit,NeonLib.lane.
   rewrite !Znth_ngen by lia.
   repeat rewrite Z.div_1_r.
   change (((regbits 8 Y mod 65536)/2^(8*j)) mod 256=Znth j (sublist 0 2 Y) 0).
   rewrite digit16_mod by lia. rewrite Znth_sublist0 by lia.
   symmetry. apply regbits_lane; try lia. exact HF.
Qed.

Lemma byte_signed_as_rvv : forall x, byte_signed x=RvvModel.s8 x.
Proof.
 intro x. unfold byte_signed,signed_last_nbits,RvvModel.s8.
 change ((if zlt (x mod 256) 128 then x mod 256 else x mod 256-256)=
         (if x mod 256 <? 128 then x mod 256 else x mod 256-256)).
 destruct(zlt (x mod 256) 128);destruct(Z.ltb_spec (x mod 256) 128);lia.
Qed.
Lemma signed_patterns : forall Y, byte_patterns Y -> signed_bytes Y=map NeonLib.s8 Y.
Proof.
 intros Y HF. unfold signed_bytes. apply map_ext_in.
 intros x Hx. rewrite byte_signed_as_rvv. apply s8_pattern.
 unfold byte_patterns in HF. rewrite Forall_forall in HF. auto.
Qed.
Lemma map_sublist_cvt : forall (f:Z->Z) lo hi Y,
 sublist lo hi (map f Y)=map f (sublist lo hi Y).
Proof. intros. unfold sublist. rewrite firstn_map,skipn_map. reflexivity. Qed.
Lemma neon_store_map : forall Y, Zlength Y=8 -> n_vst1_s8 Y=map NeonLib.s8 Y.
Proof.
 intros Y HL. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite neon_store_length,!Zlength_correct,length_map. rewrite Zlength_correct in HL. lia.
 - intros j Hj. rewrite neon_store_length in Hj. unfold n_vst1_s8,NeonLib.lane.
   rewrite Znth_ngen by lia. rewrite Znth_map_Z by lia. reflexivity.
Qed.

Lemma narrow_patterns : forall V, byte_patterns (n_vqmovn_s16 V).
Proof.
 intro V. apply Forall_forall. intros x Hx.
 unfold n_vqmovn_s16,map1,ngen in Hx. apply in_map_iff in Hx.
 destruct Hx as [j [<- Hj]]. unfold nl_qmovn_s16. apply w8_range.
Qed.
Lemma ext_patterns : forall Y n, Zlength Y=8 -> byte_patterns Y -> 0<=n<=8 ->
 byte_patterns (n_vext_s8 Y Y n).
Proof.
 intros Y n HL HF Hn. apply Forall_forall. intros x Hx.
 unfold n_vext_s8,ngen in Hx. apply in_map_iff in Hx.
 destruct Hx as [j [<- Hj]]. change (In j [0;1;2;3;4;5;6;7]) in Hj. simpl in Hj.
 assert(Hjbound:0<=j<8) by lia.
 unfold NeonLib.lane. destruct (Z.ltb_spec (j+n) 8);
 (eapply Znth_range; [exact HF|lia]).
Qed.
Lemma tail32_signed : forall Y, Zlength Y=8 -> byte_patterns Y ->
 signed_bytes (n_vst1_lane_u32 (n_vreinterpret_u32_s8 Y) 0)=sublist 0 4 (n_vst1_s8 Y).
Proof.
 intros Y HL HF. rewrite tail32_raw by assumption.
 rewrite signed_patterns by (unfold byte_patterns;apply Forall_skipn_cvt,Forall_firstn_cvt;exact HF).
 rewrite neon_store_map by assumption. apply eq_sym,map_sublist_cvt.
Qed.
Lemma tail16_signed : forall Y, Zlength Y=8 -> byte_patterns Y ->
 signed_bytes (n_vst1_lane_u16 (n_vreinterpret_u16_s8 Y) 0)=sublist 0 2 (n_vst1_s8 Y).
Proof.
 intros Y HL HF. rewrite tail16_raw by assumption.
 rewrite signed_patterns by (unfold byte_patterns;apply Forall_skipn_cvt,Forall_firstn_cvt;exact HF).
 rewrite neon_store_map by assumption. apply eq_sym,map_sublist_cvt.
Qed.
Lemma tail8_signed : forall Y, Zlength Y=8 ->
 n_vst1_lane_s8 Y 0 = sublist 0 1 (n_vst1_s8 Y).
Proof.
 intros Y HL. apply(proj2(list_eq_ext _ _ 0)). split.
 - reflexivity.
 - intros j Hj. change (0<=j<1) in Hj. assert(j=0) by lia. subst j. reflexivity.
Qed.
Lemma ext_store_prefix : forall Y n len, Zlength Y=8 -> 0<=n -> 0<=len -> n+len<=8 ->
 sublist 0 len (n_vst1_s8(n_vext_s8 Y Y n))=sublist n (n+len) (n_vst1_s8 Y).
Proof.
 intros Y n len HL Hn Hlen Hbound. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_sublist by (rewrite ?neon_store_length;lia). lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite neon_store_length;lia).
   rewrite !Znth_sublist by (rewrite ?neon_store_length;lia).
   unfold n_vst1_s8. rewrite !Znth_ngen by lia.
   unfold NeonLib.lane at 1. unfold n_vext_s8. rewrite Znth_ngen by lia.
   repeat rewrite Z.add_0_l. repeat rewrite Z.add_0_r. destruct (Z.ltb_spec (j+n) 8); [reflexivity|lia].
Qed.
Lemma sublist_cvt_window : forall A izp m ozp k n len,
 0<=k -> 0<=n -> 0<=len -> n+len<=8 -> k+8<=Zlength A ->
 sublist n (n+len) (cvt_values izp m ozp (sublist 0 8 (win_get k 8 A)))=
 cvt_values izp m ozp (sublist (k+n) (k+n+len) A).
Proof.
 intros. assert(HW:Zlength(win_get k 8 A)=8) by (unfold win_get;rewrite Zlength_sublist by lia;lia).
 rewrite (sublist_complete _ 8 HW). unfold cvt_values. rewrite map_sublist_cvt. f_equal.
 apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite Zlength_sublist by lia. rewrite Zlength_sublist by lia. lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia. unfold win_get.
   rewrite !Znth_sublist by (rewrite ?Zlength_sublist by lia;lia).
   f_equal. lia.
Qed.

Lemma ext_store_slice : forall Y n lo hi, Zlength Y=8 -> 0<=n -> 0<=lo<=hi -> n+hi<=8 ->
 sublist lo hi (n_vst1_s8(n_vext_s8 Y Y n))=sublist (lo+n) (hi+n) (n_vst1_s8 Y).
Proof.
 intros Y n lo hi HL Hn Hlo Hbound. apply(proj2(list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_sublist by (rewrite ?neon_store_length;lia). lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite neon_store_length;lia).
   rewrite !Znth_sublist by (rewrite ?neon_store_length;lia).
   unfold n_vst1_s8. rewrite !Znth_ngen by lia.
   unfold NeonLib.lane at 1. unfold n_vext_s8. rewrite Znth_ngen by lia.
   destruct (Z.ltb_spec (j+lo+n) 8); [|lia]. f_equal. unfold NeonLib.lane. f_equal. lia.
Qed.
Lemma sublist_cvt_window_bounds : forall A izp m ozp k lo hi,
 0<=k -> 0<=lo<=hi -> hi<=8 -> k+8<=Zlength A ->
 sublist lo hi (cvt_values izp m ozp (sublist 0 8 (win_get k 8 A)))=
 cvt_values izp m ozp (sublist (k+lo) (k+hi) A).
Proof.
 intros. replace hi with (lo+(hi-lo)) at 1 by lia.
 rewrite sublist_cvt_window by lia. f_equal. f_equal. lia.
Qed.
Lemma values_prefix_between : forall A izp m ozp lo hi,
 0<=lo<=hi -> hi<=Zlength A ->
 cvt_values izp m ozp (sublist 0 lo A) ++ cvt_values izp m ozp (sublist lo hi A)=
 cvt_values izp m ozp (sublist 0 hi A).
Proof.
 intros. rewrite <-cvt_values_app. f_equal. symmetry. apply sublist_split;lia.
Qed.
Lemma neon_store_expanded : forall W izp m ozp,
 cvt_input W -> -128<=izp<=127 -> 8<=Zlength W ->
 n_vst1_s8
 (n_vqmovn_s16 (n_vqaddq_s16 (n_vqrdmulhq_s16
  (n_vshlq_n_s16 (n_vsubw_s8 (n_vdupq_n_s16 izp) (n_vld1_s8 W)) 7)
  (n_vdupq_n_s16 (-m))) (n_vdupq_n_s16 ozp)))=
 cvt_values izp m ozp (sublist 0 8 W).
Proof. exact neon_store_correct. Qed.
