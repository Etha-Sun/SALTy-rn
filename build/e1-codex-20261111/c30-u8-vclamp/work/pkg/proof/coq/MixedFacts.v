From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonMixedU8.
From VektoRvv Require Import RvvModel.
From C30 Require Import Spec NeonFacts.
Local Open Scope Z_scope.
Lemma c30_mixed_lane : forall idx L u R j,
 0<=idx -> 0<=j<8 -> idx+j<Zlength L -> c30_bytes L ->
 n_vld1_u8_mix_rel idx (u8_some_pre L u) R ->
 Znth j R 0 = Znth (idx+j) L 0.
Proof.
 intros idx L u R j Hi Hj HL HB H.
 pose proof (ld1_u8_mix_some_lane idx (u8_some_pre L u) R j (Znth (idx+j) L 0) Hj) as E.
 assert (HS : Znth (idx+j) (u8_some_pre L u) None = Some (Znth (idx+j) L 0)).
 { unfold u8_some_pre. rewrite (Znth_some_pre L u (Zlength L) (idx+j) 0) by lia.
   assert (Eb : idx+j <? Zlength L = true) by (apply Z.ltb_lt;lia). rewrite Eb. reflexivity. }
 specialize (E HS H). unfold lane in E. rewrite E. unfold w8.
 apply Z.mod_small. pose proof (c30_get_range L (idx+j) HB ltac:(lia));lia.
Qed.
Lemma c30_neon8_any : forall lo hi R,
 0<=lo<=hi -> hi<=255 -> (forall j,0<=j<8 -> 0<=Znth j R 0<256) ->
 n_vmax_u8 (n_vmin_u8 R (n_vget_low_u8(n_vdupq_n_u8 hi))) (n_vget_low_u8(n_vdupq_n_u8 lo)) =
 vgen 8 (fun j=>c30_clamp lo hi (Znth j R 0)).
Proof.
 intros lo hi R Hlo Hhi HB. apply (proj2(list_eq_ext _ _ 0));split.
 - unfold n_vmax_u8,map2;rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j Hj. unfold n_vmax_u8,map2 in *;rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_vgen by lia.
   unfold n_vmin_u8,map2,lane;rewrite Znth_ngen by lia.
   unfold n_vget_low_u8,n_vget_low_s8,n_vdupq_n_u8,rep,lane;rewrite !Znth_ngen by lia.
   specialize(HB j Hj). unfold w8,nl_umin,nl_umax;rewrite !Z.mod_small by lia.
   apply c30_order;lia.
Qed.
