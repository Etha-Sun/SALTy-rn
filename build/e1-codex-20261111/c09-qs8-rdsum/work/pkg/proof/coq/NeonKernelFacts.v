From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts RvvLane.
Local Open Scope Z_scope.
Lemma neon_s8_w8 : forall x, NeonLib.s8(NeonLib.w8 x)=RvvModel.s8(RvvModel.u8 x).
Proof. intros;unfold NeonLib.s8,NeonLib.w8,RvvModel.s8,RvvModel.u8;rewrite Z.mod_mod by lia;reflexivity. Qed.
Lemma neon_s16_w16 : forall x, NeonLib.s16(NeonLib.w16 x)=RvvModel.s16(RvvModel.u16 x).
Proof. intros;unfold NeonLib.s16,NeonLib.w16,RvvModel.s16,RvvModel.u16;rewrite Z.mod_mod by lia;reflexivity. Qed.
Lemma neon_s32_w32 : forall x, NeonLib.s32(NeonLib.w32 x)=RvvModel.s32(RvvModel.u32 x).
Proof. intros;unfold NeonLib.s32,NeonLib.w32,RvvModel.s32,RvvModel.u32;rewrite Z.mod_mod by lia;reflexivity. Qed.
Lemma neon_add16_mod : forall a b, w16(s16(w16 a)+b)=w16(a+b).
Proof.
 intros;unfold w16,s16;destruct(a mod 65536 <? 32768).
 - rewrite Zplus_mod_idemp_l;reflexivity.
 - replace(a mod 65536-65536+b)with((a mod 65536+b)+(-1)*65536)by ring.
   rewrite Z.mod_add by lia;rewrite Zplus_mod_idemp_l;reflexivity.
Qed.
Lemma neon_add32_mod : forall a b, w32(s32(w32 a)+b)=w32(a+b).
Proof.
 intros;unfold w32,s32;destruct(a mod 4294967296 <? 2147483648).
 - rewrite Zplus_mod_idemp_l;reflexivity.
 - replace(a mod 4294967296-4294967296+b)with((a mod 4294967296+b)+(-1)*4294967296)by ring.
   rewrite Z.mod_add by lia;rewrite Zplus_mod_idemp_l;reflexivity.
Qed.
Lemma neon_ngen_vgen : forall {A:Type} n (f:Z->A), ngen n f=vgen n f.
Proof. reflexivity. Qed.
Lemma neon_v16_read_step : forall M b s col start count,
 0<=count -> (forall j,0<=j<8 -> -128<=rd_get M(b+(start+count)*s+col+j)<=127) ->
 n_vaddw_s8 (e1_v16 M b s col start count 8)
 (n_vld1_s8 (rd_read M(b+(start+count)*s+col)8)) = e1_v16 M b s col start(count+1)8.
Proof.
 intros M b s col start count Hc Hb.
 unfold n_vaddw_s8,map2,nl_addw_s8,n_vld1_s8,lane,e1_v16.
 rewrite !neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia.
   change (w16 (s16 (w16 (e1_range M b s (col+j) start count)) +
                 s8 (w8 (Znth j (rd_read M (b+(start+count)*s+col) 8) 0))) =
           w16 (e1_range M b s (col+j) start (count+1))).
   rewrite neon_add16_mod,neon_s8_w8,rd_read_nth by lia.
   rewrite read_byte_exact by(apply Hb;lia).
   rewrite e1_range_step by lia;f_equal.
   replace(b+(start+count)*s+col+j)with(b+(start+count)*s+(col+j))by ring;reflexivity.
Qed.
Print Assumptions neon_v16_read_step.
Print Assumptions neon_add32_mod.
Lemma neon_v16_slice : forall M b s col start count off,
 0<=off -> off+4<=8 ->
 ngen 4 (fun j=>lane(j+off)(e1_v16 M b s col start count 8))=
 e1_v16 M b s (col+off) start count 4.
Proof.
 intros;unfold lane,e1_v16;rewrite neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia.
   replace(col+(j+off))with(col+off+j)by ring;reflexivity.
Qed.
Lemma neon_v32_batch : forall M b s col rows batch,
 0<=rows ->0<=batch<=252 ->
 (forall j r,0<=j<4 ->0<=r<batch ->-128<=rd_get M(b+(rows+r)*s+(col+j))<=127) ->
 n_vaddw_s16 (e1_v32 M b s col rows 4) (e1_v16 M b s col rows batch 4)=
 e1_v32 M b s col (rows+batch)4.
Proof.
 intros M b s col rows batch Hr Hb Hbyte.
 unfold n_vaddw_s16,map2,lane,e1_v32,e1_v16;rewrite neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia.
   change (w32(s32(w32(e1_range M b s(col+j)0 rows))+
               s16(w16(e1_range M b s(col+j)rows batch)))=
           w32(e1_range M b s(col+j)0(rows+batch))).
   rewrite neon_add32_mod,neon_s16_w16,s16_u16_small.
   + rewrite(e1_range_append M b s(col+j)0 rows batch)by lia.
     replace(0+rows)with rows by lia;reflexivity.
   + pose proof(e1_range_bound M b s(col+j)rows batch (-128)127 ltac:(lia))as E.
     specialize(E ltac:(intros;apply Hbyte;lia));lia.
Qed.
Print Assumptions neon_v16_slice.
Print Assumptions neon_v32_batch.
