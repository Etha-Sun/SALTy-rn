From Coq Require Import ZArith Lia List.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib.
From NeonReuse Require Import NeonLaneStep NeonBatchFacts.
Local Open Scope Z_scope.

Lemma n_list_ext : forall (A B:list Z), Zlength A=Zlength B ->
 (forall j,0<=j<Zlength A -> Znth j A 0=Znth j B 0) -> A=B.
Proof.
 intros A B HL HN;apply (nth_ext _ _ 0 0).
 - rewrite !Zlength_correct in HL;lia.
 - intros n Hn. specialize(HN (Z.of_nat n)).
   unfold Znth in HN;rewrite Nat2Z.id in HN;apply HN;rewrite Zlength_correct;lia.
Qed.
Lemma n_ngen_ext : forall n (f g:Z->Z),0<=n ->
 (forall j,0<=j<n ->f j=g j) ->ngen n f=ngen n g.
Proof.
 intros n f g Hn H;apply n_list_ext.
 - rewrite !Zlength_ngen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_ngen in Hj by lia.
   rewrite !Znth_ngen by lia;apply H;lia.
Qed.
Lemma n_zero16 : n_vmovq_n_u16 0=n_list8 0 0 0 0 0 0 0 0.
Proof. reflexivity. Qed.
Lemma n_zero32 : n_vdupq_n_u32 0=n_list4 0 0 0 0.
Proof. reflexivity. Qed.

Lemma n_read_bytes : forall n M p,0<=n ->
 (forall q,rd_present M q ->0<=rd_get M q<=255) ->rd_window M p n ->
 ngen n (fun j=>w8(Znth j (sublist 0 n (rd_read M p n)) 0))=
 ngen n (fun j=>rd_read_lane M p j n).
Proof.
 intros n M p Hn HM HW;apply n_ngen_ext;[lia|].
 intros j Hj;rewrite Znth_sublist0 by lia;rewrite rd_read_nth by lia.
 unfold rd_read_lane;rewrite (proj2(Z.ltb_lt j n)ltac:(lia)).
 unfold w8;apply Z.mod_small;pose proof(HM (p+j)(HW j Hj));lia.
Qed.

Lemma n_chain8 : forall A X0 X1 X2 X3 X4 X5 X6 (G:Z->Z),
 (forall j,0<=j<8 ->
 rd_plain_chain16 (lane j A) (lane j X0) (lane j X1) (lane j X2)
  (lane j X3) (lane j X4) (lane j X5) (lane j X6)=G j) ->
 n_vaddw_u8 (n_vaddw_u8 (n_vaddw_u8 (n_vaddw_u8
  (n_vaddw_u8 (n_vaddw_u8 (n_vaddw_u8 A X0) X1) X2) X3) X4) X5) X6=
 ngen 8 G.
Proof.
 intros A X0 X1 X2 X3 X4 X5 X6 G H.
 unfold n_vaddw_u8,map2;apply n_ngen_ext;[lia|].
 intros j Hj;unfold lane;rewrite !Znth_ngen by lia.
 change (rd_plain_chain16 (lane j A) (lane j X0) (lane j X1)
  (lane j X2) (lane j X3) (lane j X4) (lane j X5) (lane j X6)=G j).
 apply H;lia.
Qed.

Lemma n_promote_low4 : forall (A B C:Z->Z),
 (forall j,0<=j<4 ->rs_u32(A j+B j)=C j) ->
 n_vaddw_u16 (ngen 4 A) (n_vget_low_u16 (ngen 8 B))=ngen 4 C.
Proof.
 intros A B C H;unfold n_vaddw_u16,map2,n_vget_low_u16.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold lane;rewrite !Znth_ngen by lia.
 rewrite Z.add_0_r;change(rs_u32(A j+B j)=C j);apply H;lia.
Qed.
Lemma n_promote_high4 : forall (A B C:Z->Z),
 (forall j,0<=j<4 ->rs_u32(A j+B(j+4))=C j) ->
 n_vaddw_u16 (ngen 4 A) (n_vget_high_u16 (ngen 8 B))=ngen 4 C.
Proof.
 intros A B C H;unfold n_vaddw_u16,map2,n_vget_high_u16.
 apply n_ngen_ext;[lia|].
 intros j Hj;unfold lane;rewrite !Znth_ngen by lia.
 change(rs_u32(A j+B(j+4))=C j);apply H;lia.
Qed.

Print Assumptions n_ngen_ext.
Print Assumptions n_zero16.
Print Assumptions n_zero32.
Print Assumptions n_read_bytes.
Print Assumptions n_chain8.
Print Assumptions n_promote_low4.
Print Assumptions n_promote_high4.
