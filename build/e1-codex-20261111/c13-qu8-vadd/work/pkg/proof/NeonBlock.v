From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized Casts LaneBridge ScalarBridge ListBridge.
From C13NeonFunctional Require Import NeonFunctional.
From C13Packing Require Import NeonPacking.
Local Open Scope Z_scope.
(* Reuse the exact named-library composition from the checked CEX model. *)
Definition c13_neon8 (A B : list Z) (az bz ma mb sh oz lo hi : Z) :=
  let xa := N.n_vreinterpretq_s16_u16 (N.n_vsubl_u8 A (N.n_vdup_n_u8 az)) in
  let xb := N.n_vreinterpretq_s16_u16 (N.n_vsubl_u8 B (N.n_vdup_n_u8 bz)) in
  let low := N.n_vmlaq_s32
      (N.n_vmulq_s32 (N.n_vmovl_s16 (N.n_vget_low_s16 xa)) (N.n_vdupq_n_s32 ma))
      (N.n_vmovl_s16 (N.n_vget_low_s16 xb)) (N.n_vdupq_n_s32 mb) in
  let high := N.n_vmlaq_s32
      (N.n_vmulq_s32 (N.n_vmovl_s16 (N.n_vget_high_s16 xa)) (N.n_vdupq_n_s32 ma))
      (N.n_vmovl_s16 (N.n_vget_high_s16 xb)) (N.n_vdupq_n_s32 mb) in
  let halves := N.n_vcombine_s16
      (N.n_vqmovn_s32 (N.n_vrshlq_s32 low (N.n_vdupq_n_s32 (-sh))))
      (N.n_vqmovn_s32 (N.n_vrshlq_s32 high (N.n_vdupq_n_s32 (-sh)))) in
  let bytes := N.n_vqmovun_s16 (N.n_vqaddq_s16 halves (N.n_vdupq_n_s16 oz)) in
  N.n_vmin_u8 (N.n_vmax_u8 bytes (N.n_vdup_n_u8 lo)) (N.n_vdup_n_u8 hi).


Lemma c13_neon8_lane : forall A B az bz ma mb sh oz lo hi j,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 8<=Zlength A -> 8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi -> 0<=j<8 ->
 Znth j (c13_neon8 A B az bz ma mb sh oz lo hi) 0=
 c13_lane az bz ma mb sh oz lo hi (Znth j A 0) (Znth j B 0).
Proof.
 intros A B az bz ma mb sh oz lo hi j HA HB HAl HBl Hp Hj.
 unfold c13_params in Hp. destruct Hp as [Haz [Hbz [Hma [Hmb [Hsh [Hoz [Hlo Hhi]]]]]]].
 unfold c13_neon8.
 cbv beta delta [N.n_vreinterpretq_s16_u16 N.n_vsubl_u8 N.n_vdup_n_u8
   N.n_vmlaq_s32 N.n_vmulq_s32 N.n_vmovl_s16 N.n_vget_low_s16 N.n_vget_high_s16
   N.n_vdupq_n_s32 N.n_vcombine_s16 N.n_vqmovn_s32 N.n_vrshlq_s32
   N.n_vqmovun_s16 N.n_vqaddq_s16 N.n_vdupq_n_s16 N.n_vmin_u8 N.n_vmax_u8
   N.map1 N.map2 N.map3 N.lane N.rep].
 destruct (Z_lt_ge_dec j 4) as [Hlow|Hhigh];
 repeat first [rewrite app_Znth1 by (rewrite Zlength_vgen by lia; lia)
              |rewrite app_Znth2 by (rewrite Zlength_vgen by lia; lia)
              |rewrite Zlength_vgen by lia
              |rewrite Znth_vgen by lia].
 all: replace (j-4+4) with j by lia.
 all: assert (Ha:0<=Znth j A 0<=255) by (apply c13_bytes_lane; auto; lia).
 all: assert (Hb:0<=Znth j B 0<=255) by (apply c13_bytes_lane; auto; lia).
 all: unfold N.nl_umax,N.nl_umin.
 all: assert (Eaz:N.w8 az=az) by (unfold N.w8; apply Z.mod_small; lia).
 all: assert (Ebz:N.w8 bz=bz) by (unfold N.w8; apply Z.mod_small; lia).
 all: assert (Elo:N.w8 lo=lo) by (unfold N.w8; apply Z.mod_small; lia).
 all: assert (Ehi:N.w8 hi=hi) by (unfold N.w8; apply Z.mod_small; lia).
 all: rewrite Eaz,Ebz,Elo,Ehi.
 all: rewrite c13_neon_acc by lia.
 all: rewrite c13_neon_finish by (try apply c13_acc_bound; lia).
 all: unfold c13_lane,R.clampZ; lia.
Qed.
Print Assumptions c13_neon8_lane.

Lemma c13_neon_load_bytes : forall A k,
 Forall (fun x=>0<=x<=255) (N.n_vld1_u8 (N.win_get k 8 A)).
Proof.
 intros. unfold N.n_vld1_u8,N.n_vld1_s8,N.ngen.
 apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
 destruct Hx as [j [Hx Hj]]. subst x. unfold N.w8.
 pose proof (Z.mod_pos_bound (Znth j (N.win_get k 8 A) 0) 256 ltac:(lia)). lia.
Qed.
Lemma c13_neon_load_length : forall A k,
 Zlength (N.n_vld1_u8 (N.win_get k 8 A))=8.
Proof. intros. unfold N.n_vld1_u8,N.n_vld1_s8. apply Zlength_vgen; lia. Qed.
Lemma c13_neon_load_lane : forall A k j,
 Forall (fun x=>0<=x<=255) A -> 0<=k -> k+8<=Zlength A -> 0<=j<8 ->
 Znth j (N.n_vld1_u8 (N.win_get k 8 A)) 0=Znth (k+j) A 0.
Proof.
 intros A k j HA Hk Hl Hj.
 unfold N.n_vld1_u8,N.n_vld1_s8,N.win_get.
 rewrite Znth_vgen by lia. rewrite Znth_sublist by lia.
 replace (j+k) with (k+j) by lia.
 unfold N.w8. apply Z.mod_small.
 pose proof (c13_bytes_lane A (k+j) HA ltac:(lia)). lia.
Qed.

Lemma c13_neon_store_lane : forall A B k az bz ma mb sh oz lo hi j,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi -> 0<=j<8 ->
 Znth j (N.n_vst1_u8 (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
    (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi)) 0
 =c13_lane az bz ma mb sh oz lo hi (Znth (k+j) A 0) (Znth (k+j) B 0).
Proof.
 intros A B k az bz ma mb sh oz lo hi j HA HB Hk HAl HBl Hp Hj.
 unfold N.n_vst1_u8,N.lane. rewrite Znth_vgen by lia.
 rewrite c13_neon8_lane by
   (first [apply c13_neon_load_bytes | rewrite c13_neon_load_length; lia | assumption]).
 rewrite !c13_neon_load_lane by (try assumption; lia). reflexivity.
Qed.

Lemma c13_neon_prefix : forall A B k az bz ma mb sh oz lo hi,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi ->
 c13_values k az bz ma mb sh oz lo hi A B ++
 N.n_vst1_u8 (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
   (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi)
 =c13_values (k+8) az bz ma mb sh oz lo hi A B.
Proof.
 intros A B k az bz ma mb sh oz lo hi HA HB Hk HAl HBl Hp.
 assert (Hs:forall V, Zlength(N.n_vst1_u8 V)=8).
 { intros. unfold N.n_vst1_u8. apply Zlength_vgen; lia. }
 apply c13_list_ext.
 - rewrite Zlength_app, !c13_values_length, Hs by lia. lia.
 - intros j Hj. rewrite Zlength_app, c13_values_length, Hs in Hj by lia.
   destruct (Z_lt_ge_dec j k).
   + rewrite app_Znth1 by (rewrite c13_values_length by lia; lia).
     rewrite !c13_values_lane by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite c13_values_length by lia; lia).
     rewrite c13_values_length by lia.
     rewrite c13_neon_store_lane by (try assumption; lia).
     rewrite c13_values_lane by lia.
     replace (k+(j-k)) with j by lia. reflexivity.
Qed.

Print Assumptions c13_neon_load_bytes.
Print Assumptions c13_neon_load_length.
Print Assumptions c13_neon_load_lane.
Print Assumptions c13_neon_store_lane.
Print Assumptions c13_neon_prefix.

Lemma c13_neon8_length : forall A B az bz ma mb sh oz lo hi,
 Zlength (c13_neon8 A B az bz ma mb sh oz lo hi)=8.
Proof.
 intros. unfold c13_neon8,N.n_vmin_u8,N.map2. apply Zlength_vgen; lia.
Qed.
Lemma c13_neon_loaded_lane : forall A B k az bz ma mb sh oz lo hi j,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi -> 0<=j<8 ->
 Znth j (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
    (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi) 0
 =c13_lane az bz ma mb sh oz lo hi (Znth (k+j) A 0) (Znth (k+j) B 0).
Proof.
 intros A B k az bz ma mb sh oz lo hi j HA HB Hk HAl HBl Hp Hj.
 rewrite c13_neon8_lane by
   (first [apply c13_neon_load_bytes | rewrite c13_neon_load_length; lia | assumption]).
 rewrite !c13_neon_load_lane by (try assumption; lia). reflexivity.
Qed.
Lemma c13_neon_loaded_bytes : forall A B k az bz ma mb sh oz lo hi,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi ->
 Forall (fun x=>0<=x<=255)
 (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
    (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi).
Proof.
 intros A B k az bz ma mb sh oz lo hi HA HB Hk HAl HBl Hp.
 apply c13_bytes_intro. intros j Hj. rewrite c13_neon8_length in Hj.
 rewrite c13_neon_loaded_lane by (try assumption; lia).
 unfold c13_lane. unfold c13_params in Hp.
 destruct Hp as [Haz [Hbz [Hma [Hmb [Hsh [Hoz [Hlo Hhi]]]]]]]. lia.
Qed.

Lemma c13_neon_partial_prefix : forall A B k n az bz ma mb sh oz lo hi,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> 0<=n<=8 -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi ->
 c13_values k az bz ma mb sh oz lo hi A B ++
 sublist 0 n (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
   (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi)
 =c13_values (k+n) az bz ma mb sh oz lo hi A B.
Proof.
 intros A B k n az bz ma mb sh oz lo hi HA HB Hk Hn HAl HBl Hp.
 apply c13_list_ext.
 - rewrite Zlength_app, !c13_values_length by lia.
   rewrite Zlength_sublist by (rewrite ?c13_neon8_length; lia). lia.
 - intros j Hj. rewrite Zlength_app, c13_values_length in Hj by lia.
   rewrite Zlength_sublist in Hj by (rewrite ?c13_neon8_length; lia).
   destruct (Z_lt_ge_dec j k).
   + rewrite app_Znth1 by (rewrite c13_values_length by lia; lia).
     rewrite !c13_values_lane by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite c13_values_length by lia; lia).
     rewrite c13_values_length by lia. rewrite Znth_sublist0 by lia.
     rewrite c13_neon_loaded_lane by (try assumption; lia).
     rewrite c13_values_lane by lia.
     replace (k+(j-k)) with j by lia. reflexivity.
Qed.

Lemma c13_neon_tail_prefix : forall A B k n az bz ma mb sh oz lo hi,
 Forall (fun x=>0<=x<=255) A -> Forall (fun x=>0<=x<=255) B ->
 0<=k -> 0<=n<8 -> k+8<=Zlength A -> k+8<=Zlength B ->
 c13_params az bz ma mb sh oz lo hi ->
 c13_values k az bz ma mb sh oz lo hi A B ++
 c13_neon_tail_bytes (c13_neon8 (N.n_vld1_u8 (N.win_get k 8 A))
   (N.n_vld1_u8 (N.win_get k 8 B)) az bz ma mb sh oz lo hi) n
 =c13_values (k+n) az bz ma mb sh oz lo hi A B.
Proof.
 intros. rewrite c13_neon_tail_values by
  (first [apply c13_neon_loaded_bytes; assumption | apply c13_neon8_length | assumption]).
 apply c13_neon_partial_prefix; try assumption; lia.
Qed.

Print Assumptions c13_neon8_length.
Print Assumptions c13_neon_loaded_lane.
Print Assumptions c13_neon_loaded_bytes.
Print Assumptions c13_neon_partial_prefix.
Print Assumptions c13_neon_tail_prefix.
