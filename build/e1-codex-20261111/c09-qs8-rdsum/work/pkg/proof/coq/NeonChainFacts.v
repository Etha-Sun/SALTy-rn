From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import C005Bounds KernelMemoryFacts RvvLane NeonKernelFacts NeonGroupFacts.
Local Open Scope Z_scope.
Lemma neon_read_add_vector : forall M p f,
 (forall j,0<=j<8 ->-128<=rd_get M(p+j)<=127) ->
 n_vaddw_s8 (vgen 8(fun j=>w16(f j))) (n_vld1_s8(rd_read M p 8))=
 vgen 8(fun j=>w16(f j+rd_get M(p+j))).
Proof.
 intros M p f HB;unfold n_vaddw_s8,map2,nl_addw_s8,n_vld1_s8,lane;rewrite !neon_ngen_vgen.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia.
   rewrite neon_add16_mod,neon_s8_w8,rd_read_nth by lia.
   rewrite read_byte_exact by(apply HB;lia);reflexivity.
Qed.
Lemma neon_read_chain : forall ps M f,
 (forall p j,In p ps ->0<=j<8 ->-128<=rd_get M(p+j)<=127) ->
 fold_left(fun A p=>n_vaddw_s8 A(n_vld1_s8(rd_read M p 8)))ps(vgen 8(fun j=>w16(f j)))=
 vgen 8(fun j=>w16(f j+sumz(map(fun p=>rd_get M(p+j))ps))).
Proof.
 induction ps as[|p ps IH];intros M f HB.
 - cbn[fold_left map];unfold vgen;apply map_ext;intros j;f_equal;unfold sumz;cbn;lia.
 - cbn[fold_left]. rewrite neon_read_add_vector by(intros;apply HB;cbn;auto).
   rewrite IH by(intros;apply HB;cbn;auto).
   unfold vgen;apply map_ext;intros j;f_equal;unfold sumz;cbn;lia.
Qed.
Print Assumptions neon_read_add_vector.
Print Assumptions neon_read_chain.
Lemma neon_v16_group7 : forall M b s col start count cb p0 p1 p2 p3 p4 p5 p6,
 0<=count ->0<=cb ->
 (forall p j,In p (p0::p1::p2::p3::p4::p5::p6::nil) ->0<=j<8 ->-128<=rd_get M(p+j)<=127) ->
 (forall j,0<=j<8 ->
 rd_get M(p0+j)=e1_group_row M b s(col+j)(start+count)cb 0 /\
 rd_get M(p1+j)=e1_group_row M b s(col+j)(start+count)cb 1 /\
 rd_get M(p2+j)=e1_group_row M b s(col+j)(start+count)cb 2 /\
 rd_get M(p3+j)=e1_group_row M b s(col+j)(start+count)cb 3 /\
 rd_get M(p4+j)=e1_group_row M b s(col+j)(start+count)cb 4 /\
 rd_get M(p5+j)=e1_group_row M b s(col+j)(start+count)cb 5 /\
 rd_get M(p6+j)=e1_group_row M b s(col+j)(start+count)cb 6) ->
 fold_left(fun A p=>n_vaddw_s8 A(n_vld1_s8(rd_read M p 8)))
 (p0::p1::p2::p3::p4::p5::p6::nil)(e1_v16 M b s col start count 8)=
 e1_v16 M b s col start(count+Z.min cb 7)8.
Proof.
 intros M b s col start count cb p0 p1 p2 p3 p4 p5 p6 Hcount Hcb HB HV.
 unfold e1_v16 at 1;rewrite neon_read_chain by exact HB.
 unfold e1_v16;apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite ?Zlength_vgen in Hj by lia;rewrite !Znth_vgen by lia.
   specialize(HV j ltac:(lia));destruct HV as[H0[H1[H2[H3[H4[H5 H6]]]]]].
   unfold sumz;cbn[map fold_right];rewrite H0,H1,H2,H3,H4,H5,H6.
   pose proof(e1_group7_column M b s(col+j)(start+count)cb Hcb)as E.
   unfold e1_group7 in E.
   rewrite e1_range_append by(apply Z.min_glb;lia)||lia.
   unfold w16,u16;f_equal;lia.
Qed.
Print Assumptions neon_v16_group7.
