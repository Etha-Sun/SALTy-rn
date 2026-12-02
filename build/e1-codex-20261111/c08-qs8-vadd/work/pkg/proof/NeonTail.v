From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From compcert.lib Require Import Coqlib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C08 Require Import Qs8Spec Qs8Neon Qs8NeonFacts ByteBridge.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Open Scope Z_scope.

Lemma modulo_digit : forall x d c,
 0<d -> 0<c -> ((x mod (d*256*c))/d) mod 256 = (x/d) mod 256.
Proof.
 intros x d c Hd Hc.
 replace (d*256*c) with (d*(256*c)) by ring.
 rewrite Z.rem_mul_r by lia.
 replace (d*((x/d) mod (256*c))) with (((x/d) mod (256*c))*d) by ring.
 rewrite Z.div_add, Z.mod_div, Z.add_0_l by lia.
 rewrite Z.rem_mul_r by lia.
 replace (256*((x/d/256) mod c)) with (((x/d/256) mod c)*256) by ring.
 rewrite Z.mod_add, Z.mod_mod by lia. reflexivity.
Qed.

Lemma signed_view_s8 : forall x, 0<=x<256 -> byte_signed x = s8 x.
Proof.
 intros x H; unfold byte_signed, signed_last_nbits, s8.
 change ((if zlt (x mod 256) 128 then x mod 256 else x mod 256-256) =
  (if x <? 128 then x else x-256)).
 rewrite Z.mod_small by lia.
 destruct (zlt x 128); destruct (Z.ltb_spec x 128); lia.
Qed.

Lemma qs8_neon_block8_length : forall azp bzp am bm sh ozp omin omax A B,
 Zlength (qs8_neon_block8 azp bzp am bm sh ozp omin omax A B)=8.
Proof. intros; unfold qs8_neon_block8,n_vmin_s8,map2; apply Zlength_ngen; lia. Qed.

Lemma qs8_neon_block8_bits_nth : forall azp bzp am bm sh ozp omin omax A B j,
 0<=j<8 -> 0<=Znth j (qs8_neon_block8 azp bzp am bm sh ozp omin omax A B) 0<256.
Proof.
 intros azp bzp am bm sh ozp omin omax A B j Hj.
 unfold qs8_neon_block8,n_vmin_s8,n_vmax_s8,n_vqmovn_s16,n_vget_low_s8,n_vdupq_n_s8,map1,map2,rep,lane.
 repeat rewrite Znth_ngen by lia.
 unfold nl_smin8, nl_smax8, nl_qmovn_s16.
 repeat match goal with |- context [if ?p then _ else _] => destruct p end; apply w8_range.
Qed.

Lemma Forall_of_Znth : forall (l:list Z) P,
 (forall j,0<=j<Zlength l -> P (Znth j l 0)) -> Forall P l.
Proof.
 intros l P H. apply Forall_forall; intros x Hx.
 apply In_nth with (d:=0) in Hx. destruct Hx as [n [Hn E]].
 subst x. specialize (H (Z.of_nat n)).
 unfold Znth in H; rewrite Nat2Z.id in H. apply H.
 rewrite Zlength_correct. lia.
Qed.

Lemma qs8_neon_block8_bits : forall azp bzp am bm sh ozp omin omax A B,
 Forall (fun x=>0<=x<256) (qs8_neon_block8 azp bzp am bm sh ozp omin omax A B).
Proof.
 intros. apply Forall_of_Znth; intros j Hj.
 rewrite qs8_neon_block8_length in Hj. apply qs8_neon_block8_bits_nth; lia.
Qed.

Definition store4 X := byte_signed_list (n_vst1_lane_u32 (n_vreinterpret_u32_s8 X) 0).
Definition store2 X := byte_signed_list (n_vst1_lane_u16 (n_vreinterpret_u16_s8 X) 0).
Definition store1 X := n_vst1_lane_s8 X 0.

Lemma store4_prefix : forall X,
 Zlength X=8 -> Forall (fun x=>0<=x<256) X ->
 store4 X = sublist 0 4 (n_vst1_s8 X).
Proof.
 intros X HX HF. apply list_ext_Znth.
 - unfold store4,byte_signed_list,n_vst1_lane_u32,bytes_of,n_vst1_s8.
   rewrite Zlength_map_Z, !Zlength_ngen by lia.
   rewrite Zlength_sublist by (rewrite Zlength_ngen; lia). ring.
 - intros j Hj.
   unfold store4,byte_signed_list,n_vst1_lane_u32,bytes_of in *.
   rewrite Zlength_map_Z,Zlength_ngen in Hj by lia.
   rewrite Znth_map_in by (rewrite Zlength_ngen;lia).
   rewrite Znth_ngen by lia.
   unfold n_vreinterpret_u32_s8,regcast,regsplit,lane.
   rewrite Znth_ngen by lia.
   rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
   change (byte_signed (((regbits 8 X mod 4294967296)/2^(8*j)) mod 256) =
     Znth j (sublist 0 4 (n_vst1_s8 X)) 0).
   rewrite signed_view_s8 by (apply Z.mod_pos_bound;lia).
   rewrite Znth_sublist by (rewrite ?Zlength_ngen; unfold n_vst1_s8; rewrite ?Zlength_ngen;lia).
   rewrite Z.add_0_r. unfold n_vst1_s8,lane. rewrite Znth_ngen by lia.
   rewrite (regbits_lane 8 X j) by (try assumption;lia).
   f_equal.
   assert (j=0 \/ j=1 \/ j=2 \/ j=3) as E by lia.
   destruct E as [E|[E|[E|E]]];subst j.
   + exact (modulo_digit (regbits 8 X) 1 16777216 ltac:(lia) ltac:(lia)).
   + exact (modulo_digit (regbits 8 X) 256 65536 ltac:(lia) ltac:(lia)).
   + exact (modulo_digit (regbits 8 X) 65536 256 ltac:(lia) ltac:(lia)).
   + exact (modulo_digit (regbits 8 X) 16777216 1 ltac:(lia) ltac:(lia)).
Qed.
Print Assumptions modulo_digit.
Print Assumptions qs8_neon_block8_bits.
Print Assumptions store4_prefix.

Lemma store2_prefix : forall X,
 Zlength X=8 -> Forall (fun x=>0<=x<256) X ->
 store2 X = sublist 0 2 (n_vst1_s8 X).
Proof.
 intros X HX HF. apply list_ext_Znth.
 - unfold store2,byte_signed_list,n_vst1_lane_u16,bytes_of,n_vst1_s8.
   rewrite Zlength_map_Z, !Zlength_ngen by lia.
   rewrite Zlength_sublist by (rewrite Zlength_ngen; lia). ring.
 - intros j Hj.
   unfold store2,byte_signed_list,n_vst1_lane_u16,bytes_of in *.
   rewrite Zlength_map_Z,Zlength_ngen in Hj by lia.
   rewrite Znth_map_in by (rewrite Zlength_ngen;lia).
   rewrite Znth_ngen by lia.
   unfold n_vreinterpret_u16_s8,regcast,regsplit,lane.
   rewrite Znth_ngen by lia.
   rewrite Z.mul_0_r, Z.pow_0_r, Z.div_1_r.
   change (byte_signed (((regbits 8 X mod 65536)/2^(8*j)) mod 256) =
     Znth j (sublist 0 2 (n_vst1_s8 X)) 0).
   rewrite signed_view_s8 by (apply Z.mod_pos_bound;lia).
   rewrite Znth_sublist by (rewrite ?Zlength_ngen; unfold n_vst1_s8; rewrite ?Zlength_ngen;lia).
   rewrite Z.add_0_r. unfold n_vst1_s8,lane. rewrite Znth_ngen by lia.
   rewrite (regbits_lane 8 X j) by (try assumption;lia).
   f_equal.
   assert (j=0 \/ j=1) as E by lia. destruct E as [E|E];subst j.
   + exact (modulo_digit (regbits 8 X) 1 256 ltac:(lia) ltac:(lia)).
   + exact (modulo_digit (regbits 8 X) 256 1 ltac:(lia) ltac:(lia)).
Qed.

Lemma vext_length : forall X m, Zlength (n_vext_s8 X X m)=8.
Proof. intros; unfold n_vext_s8; apply Zlength_ngen; lia. Qed.
Lemma vext_nth : forall X m j, 0<=m<=7 -> 0<=j<8 ->
 Znth j (n_vext_s8 X X m) 0 = Znth ((j+m) mod 8) X 0.
Proof.
 intros X m j Hm Hj. unfold n_vext_s8,lane. rewrite Znth_ngen by lia.
 destruct (Z.ltb_spec (j+m) 8).
 - rewrite Z.mod_small by lia. reflexivity.
 - assert (E:(j+m) mod 8=j+m-8).
   { symmetry; apply (Z.mod_unique_pos (j+m) 8 1);lia. }
   rewrite E. reflexivity.
Qed.
Lemma vext_bits : forall X m, Zlength X=8 -> Forall (fun x=>0<=x<256) X ->
 0<=m<=7 -> Forall (fun x=>0<=x<256) (n_vext_s8 X X m).
Proof.
 intros X m HX HF Hm. apply Forall_of_Znth; intros j Hj.
 rewrite vext_length in Hj. rewrite vext_nth by lia.
 apply (Znth_range X 0 256); [assumption|rewrite HX;apply Z.mod_pos_bound;lia].
Qed.
Lemma vext_store_window : forall X m lo hi,
 0<=m<=7 -> 0<=lo<=hi -> hi+m<=8 ->
 sublist lo hi (n_vst1_s8 (n_vext_s8 X X m)) = sublist (m+lo) (m+hi) (n_vst1_s8 X).
Proof.
 intros X m lo hi Hm HL HH. apply list_ext_Znth.
 - rewrite !Zlength_sublist by (unfold n_vst1_s8;rewrite ?Zlength_ngen by lia;lia). ring.
 - intros j Hj. rewrite Zlength_sublist in Hj by (unfold n_vst1_s8;rewrite ?Zlength_ngen by lia;lia).
   rewrite !Znth_sublist by (unfold n_vst1_s8;rewrite ?Zlength_ngen by lia;lia).
   unfold n_vst1_s8,lane. rewrite !Znth_ngen by lia.
   rewrite vext_nth by lia. rewrite Z.mod_small by lia. f_equal; f_equal;ring.
Qed.
Lemma store1_prefix : forall X, store1 X=sublist 0 1 (n_vst1_s8 X).
Proof. intros; unfold store1,n_vst1_lane_s8,n_vst1_s8,ngen,lane,sublist. reflexivity. Qed.

Definition tail_bytes (b:Z) X :=
 match b with
 | 1 => store1 X
 | 2 => store2 X
 | 3 => store2 X ++ store1 (n_vext_s8 X X 2)
 | 4 => store4 X
 | 5 => store4 X ++ store1 (n_vext_s8 X X 4)
 | 6 => store4 X ++ store2 (n_vext_s8 X X 4)
 | 7 => store4 X ++ store2 (n_vext_s8 X X 4) ++
        store1 (n_vext_s8 (n_vext_s8 X X 4) (n_vext_s8 X X 4) 2)
 | _ => nil end.
Ltac vec8 := first [assumption|apply vext_length|apply vext_bits;vec8|lia].
Lemma tail_bytes_prefix : forall b X,
 1<=b<=7 -> Zlength X=8 -> Forall (fun x=>0<=x<256) X ->
 tail_bytes b X=sublist 0 b (n_vst1_s8 X).
Proof.
 intros b X Hb HX HF. assert (b=1 \/ b=2 \/ b=3 \/ b=4 \/ b=5 \/ b=6 \/ b=7) as E by lia.
 destruct E as [E|[E|[E|[E|[E|[E|E]]]]]];subst b;cbn [tail_bytes];
 repeat rewrite store4_prefix by vec8;
 repeat rewrite store2_prefix by vec8;
 repeat rewrite store1_prefix;
 repeat rewrite vext_store_window by lia;
 repeat rewrite <- sublist_split by lia; reflexivity.
Qed.
Print Assumptions store2_prefix.
Print Assumptions vext_nth.
Print Assumptions tail_bytes_prefix.

Lemma vgen_prefix : forall n m (f:Z->Z), 0<=m<=n ->
 sublist 0 m (RvvModel.vgen n f)=RvvModel.vgen m f.
Proof.
 intros n m f Hm. apply list_ext_Znth.
 - rewrite Zlength_sublist by (rewrite RvvModel.Zlength_vgen by lia;lia).
   rewrite RvvModel.Zlength_vgen by lia. ring.
 - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite RvvModel.Zlength_vgen by lia;lia).
   rewrite Znth_sublist0 by lia. rewrite !RvvModel.Znth_vgen by lia. reflexivity.
Qed.

Lemma neon_tail_prefix_step : forall k b azp bzp am bm sh ozp omin omax A B,
 0<=k -> 1<=b<=7 -> k+8<=Zlength A -> k+8<=Zlength B ->
 -128<=azp<=127 -> -128<=bzp<=127 -> 1<=sh<=30 ->
 -32768<=ozp<=32767 -> -128<=omin<=127 -> -128<=omax<=127 ->
 (forall j,0<=j<Zlength A -> -128<=Znth j A 0<=127) ->
 (forall j,0<=j<Zlength B -> -128<=Znth j B 0<=127) ->
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 k A) (sublist 0 k B) ++
 tail_bytes b (qs8_neon_block8 azp bzp am bm sh ozp omin omax (win_get k 8 A) (win_get k 8 B)) =
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 (k+b) A) (sublist 0 (k+b) B).
Proof.
 intros k b azp bzp am bm sh ozp omin omax A B Hk Hb HA HB Haz Hbz Hsh Hz Hmin Hmax RA RB.
 rewrite tail_bytes_prefix by (try apply qs8_neon_block8_length;try apply qs8_neon_block8_bits;lia).
 rewrite qs8_neon_block8_as_vgen by (try assumption;intros;unfold win_get;rewrite Znth_sublist by lia;first [apply RA|apply RB];lia).
 rewrite vgen_prefix by lia. unfold win_get.
 rewrite RvvChunk.qs8_vgen_window by lia.
 rewrite (sublist_split 0 (k+b) k A),(sublist_split 0 (k+b) k B) by lia.
 symmetry. apply qs8_app. apply Nat2Z.inj.
 rewrite <- !Zlength_correct,!Zlength_sublist by lia. reflexivity.
Qed.
Print Assumptions vgen_prefix.
Print Assumptions neon_tail_prefix_step.
