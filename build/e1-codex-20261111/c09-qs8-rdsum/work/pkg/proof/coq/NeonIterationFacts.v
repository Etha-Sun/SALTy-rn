From Coq Require Import ZArith List Lia.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonMemoryFacts NeonWindowFacts NeonGroupFacts NeonChainFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma neon_iteration_values : forall M b rows ch stride k r cb p0 p1 p2 p3 p4 p5 p6 zero width off,
 e1_inputs M b rows ch stride ->e1_zero M zero rows ch ->
 0<r<=rows ->0<cb<=e1_min252 r ->(rows-r)mod 252=0 ->(e1_min252 r-cb)mod 7=0 ->
 0<=k ->0<=off ->off+8<=width ->k+width<=ch+7 ->width<=Z.max 8(Z.min 32 ch) ->
 (forall p,rd_present M p ->0<=p<=18446744073709551615) ->
 (forall p,rd_present M p ->-128<=rd_get M p<=127) ->
 e1_selected cb 0 p0(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+0)*stride))zero ->
 e1_selected cb 1 p1(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+1)*stride))zero ->
 e1_selected cb 2 p2(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+2)*stride))zero ->
 e1_selected cb 3 p3(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+3)*stride))zero ->
 e1_selected cb 4 p4(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+4)*stride))zero ->
 e1_selected cb 5 p5(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+5)*stride))zero ->
 e1_selected cb 6 p6(e1_u64(b+k+(rows-r+(e1_min252 r-cb)+6)*stride))zero ->
 fold_left(fun A p=>n_vaddw_s8 A(n_vld1_s8(win_get off 8(rd_read M p width))))(p0::p1::p2::p3::p4::p5::p6::nil)(e1_v16 M b stride(k+off)(rows-r)(e1_done r cb)8)=
 e1_v16 M b stride(k+off)(rows-r)(e1_done r(cb-7))8.
Proof.
 intros M b rows ch stride k r cb p0 p1 p2 p3 p4 p5 p6 zero width off
 Hin Hz HR HC Progress Step HK HO HW Hspan HZ HA HB S0 S1 S2 S3 S4 S5 S6.
 assert(DC:e1_done r cb=e1_min252 r-cb)by(unfold e1_done;apply Z.min_r;lia).
 assert(DNon:0<=e1_done r cb)by(rewrite DC;lia).
 pose proof(e1_selected_row M b rows ch stride k r cb 0 p0 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S0)as[W0 V0].
 pose proof(e1_selected_row M b rows ch stride k r cb 1 p1 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S1)as[W1 V1].
 pose proof(e1_selected_row M b rows ch stride k r cb 2 p2 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S2)as[W2 V2].
 pose proof(e1_selected_row M b rows ch stride k r cb 3 p3 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S3)as[W3 V3].
 pose proof(e1_selected_row M b rows ch stride k r cb 4 p4 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S4)as[W4 V4].
 pose proof(e1_selected_row M b rows ch stride k r cb 5 p5 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S5)as[W5 V5].
 pose proof(e1_selected_row M b rows ch stride k r cb 6 p6 zero width
 HA Hin Hz HR HC ltac:(lia) Progress Step HK ltac:(lia) Hspan HZ S6)as[W6 V6].
 cbn[fold_left];unfold win_get;rewrite !rd_read_sublist by lia.
 change(fold_left(fun A p=>n_vaddw_s8 A(n_vld1_s8(rd_read M p 8)))((p0+off)::(p1+off)::(p2+off)::(p3+off)::(p4+off)::(p5+off)::(p6+off)::nil)(e1_v16 M b stride(k+off)(rows-r)(e1_done r cb)8)=
 e1_v16 M b stride(k+off)(rows-r)(e1_done r(cb-7))8).
 rewrite e1_done_step7 by lia.
 apply(neon_v16_group7 M b stride(k+off)(rows-r)(e1_done r cb)cb
 (p0+off) (p1+off) (p2+off) (p3+off) (p4+off) (p5+off) (p6+off)).
 - exact DNon.
 - lia.
 - intros p lane HIn HL;cbn in HIn.
   destruct HIn as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst p.
   + apply HB;replace(p0+off+lane)with(p0+(off+lane))by ring;apply W0;lia.
   + apply HB;replace(p1+off+lane)with(p1+(off+lane))by ring;apply W1;lia.
   + apply HB;replace(p2+off+lane)with(p2+(off+lane))by ring;apply W2;lia.
   + apply HB;replace(p3+off+lane)with(p3+(off+lane))by ring;apply W3;lia.
   + apply HB;replace(p4+off+lane)with(p4+(off+lane))by ring;apply W4;lia.
   + apply HB;replace(p5+off+lane)with(p5+(off+lane))by ring;apply W5;lia.
   + apply HB;replace(p6+off+lane)with(p6+(off+lane))by ring;apply W6;lia.
 - intros lane HL;repeat split.
   + replace(p0+off+lane)with(p0+(off+lane))by ring.
     rewrite(V0(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+0)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+0*stride+(k+off+lane))by ring;reflexivity.
   + replace(p1+off+lane)with(p1+(off+lane))by ring.
     rewrite(V1(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+1)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+1*stride+(k+off+lane))by ring;reflexivity.
   + replace(p2+off+lane)with(p2+(off+lane))by ring.
     rewrite(V2(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+2)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+2*stride+(k+off+lane))by ring;reflexivity.
   + replace(p3+off+lane)with(p3+(off+lane))by ring.
     rewrite(V3(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+3)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+3*stride+(k+off+lane))by ring;reflexivity.
   + replace(p4+off+lane)with(p4+(off+lane))by ring.
     rewrite(V4(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+4)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+4*stride+(k+off+lane))by ring;reflexivity.
   + replace(p5+off+lane)with(p5+(off+lane))by ring.
     rewrite(V5(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+5)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+5*stride+(k+off+lane))by ring;reflexivity.
   + replace(p6+off+lane)with(p6+(off+lane))by ring.
     rewrite(V6(off+lane)ltac:(lia));unfold e1_group_row,e1_row_address;rewrite DC.
     replace(b+(rows-r+(e1_min252 r-cb)+6)*stride+(k+(off+lane)))with
       (b+(rows-r+(e1_min252 r-cb))*stride+6*stride+(k+off+lane))by ring;reflexivity.
Qed.
Print Assumptions neon_iteration_values.
