(* Kernel-specific facts over the published v1.6 model. No intrinsic contracts
   are defined here. These lemmas do not claim the C kernel's VC_Correct. *)
From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvModel.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Reused from unified rvv/crosscheck/XcList.v::Znth_sublist_ge. *)
Lemma xt_Znth_sublist : forall (l : list Z) lo hi i,
  0 <= lo -> 0 <= i -> i < hi-lo ->
  Znth i (sublist lo hi l) 0 = Znth (i+lo) l 0.
Proof.
  intros l lo hi i Hlo Hi Hlt. unfold Znth, sublist.
  rewrite List.nth_skipn, List.nth_firstn.
  assert (Hb : (Z.to_nat lo + Z.to_nat i <? Z.to_nat hi)%nat = true)
    by (apply Nat.ltb_lt; lia).
  rewrite Hb. f_equal. lia.
Qed.

Lemma xt_tuple_component_lane : forall nf N vl off stride L T c j,
  0 < N -> 0 <= vl <= N -> 0 <= c < nf -> 0 <= j < vl ->
  Znth j (rv_vget_list N c (rv_strided_tuple nf N vl off stride L T)) 0
  = rv_mem_u32 L (off+j*stride+4*c).
Proof.
  intros nf N vl off stride L T c j HN Hvl Hc Hj.
  unfold rv_vget_list. rewrite xt_Znth_sublist by nia.
  rewrite rv_strided_lane by nia.
  assert (Hm : (j+c*N) mod N = j).
  { rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (Hd : (j+c*N)/N = c).
  { rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
  assert (Hactive : (j <? vl) = true) by (apply Z.ltb_lt; lia).
  rewrite Hm, Hd, Hactive. reflexivity.
Qed.

Lemma xt_tuple_tail_irrelevant : forall nf N vl off stride L T1 T2 c j,
  0 < N -> 0 <= vl <= N -> 0 <= c < nf -> 0 <= j < vl ->
  Znth j (rv_vget_list N c (rv_strided_tuple nf N vl off stride L T1)) 0
  = Znth j (rv_vget_list N c (rv_strided_tuple nf N vl off stride L T2)) 0.
Proof.
  intros. rewrite !xt_tuple_component_lane by assumption. reflexivity.
Qed.

(* A segment beginning at row bh, column bw loads exactly the transposed
   coordinates; this applies to 2/3/4-segment calls and nf=1 (vlse). *)
Lemma xt_segment_transpose_address : forall nf N vl bh bw stride L T c j,
  0 < N -> 0 <= vl <= N -> 0 <= c < nf -> 0 <= j < vl ->
  Znth j (rv_vget_list N c
    (rv_strided_tuple nf N vl (bh*stride+4*bw) stride L T)) 0
  = rv_mem_u32 L ((bh+j)*stride+4*(bw+c)).
Proof.
  intros. rewrite xt_tuple_component_lane by assumption.
  f_equal. ring.
Qed.

Lemma xt_vl_progress : forall N vf H bh,
  0 < N -> vsl_ok N vf -> 0 <= bh < H ->
  bh < bh + vf (H-bh) <= H /\ 1 <= vf (H-bh) <= N.
Proof.
  intros N vf H bh HN Hv Hb.
  pose proof (vsl_ok_bounds N vf (H-bh) HN Hv ltac:(lia)). lia.
Qed.

Lemma xt_column_coordinates : forall W c,
  0 <= c < W ->
  0 <= c/8 /\ 0 <= c mod 8 < 8 /\ c = 8*(c/8)+c mod 8 /\
  8*(c/8) < W.
Proof.
  intros W c Hc.
  pose proof (Z.div_mod c 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound c 8 ltac:(lia)).
  assert (0 <= c/8) by (apply Z.div_pos; lia).
  lia.
Qed.

(* The 8-column body is two legal nf=4 tuples. *)
Lemma xt_body_groups : forall c, 0 <= c < 8 ->
  (0 <= c < 4) \/ (4 <= c < 8 /\ 0 <= c-4 < 4).
Proof. intros. lia. Qed.

(* This is precisely the grouping of the original switch: nf=t for t<=4,
   otherwise nf=4 at offset 0 followed by nf=t-4 at offset 4. *)
Lemma xt_tail_groups : forall t c, 1 <= t <= 7 -> 0 <= c < t ->
  (t <= 4 /\ 1 <= t <= 4 /\ 0 <= c < t) \/
  (4 < t /\ ((0 <= c < 4) \/
    (4 <= c /\ 1 <= t-4 <= 3 /\ 0 <= c-4 < t-4))).
Proof. intros. lia. Qed.

Lemma xt_profiles : forall N, N=8 \/ N=16 \/ N=32 -> 0 < N.
Proof. intros. lia. Qed.

Print Assumptions xt_Znth_sublist.
Print Assumptions xt_tuple_component_lane.
Print Assumptions xt_tuple_tail_irrelevant.
Print Assumptions xt_segment_transpose_address.
Print Assumptions xt_vl_progress.
Print Assumptions xt_column_coordinates.
Print Assumptions xt_body_groups.
Print Assumptions xt_tail_groups.
Print Assumptions xt_profiles.

From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From XtRvv Require Import NeonModel ByteBridge RvvDomain.

Lemma xt_rvv_word_aligned : forall I j,
 rv_mem_u32 I (4*j)=w32 (Znth j I 0).
Proof.
 intros I j.
 assert(Hc:forall c,0<=c<4 -> (4*j+c)/4=j /\ (4*j+c) mod 4=c).
 { intros c Hc. split; symmetry.
   - apply Z.div_unique_pos with (r:=c);lia.
   - apply Z.mod_unique_pos with (q:=j);lia. }
 unfold rv_mem_u32,rv_mem_byte.
 replace (4*j) with (4*j+0) at 1 by ring.
 repeat match goal with
 | |- context [(4*j+?c)/4] => rewrite (proj1(Hc c ltac:(lia)))
 | |- context [(4*j+?c) mod 4] => rewrite (proj2(Hc c ltac:(lia)))
 end.
 replace ((4*j)/4) with j by (apply Z.div_unique_pos with (r:=0);lia).
 replace ((4*j) mod 4) with 0 by (apply Z.mod_unique_pos with (q:=j);lia).
 unfold u8. cbn [Z.mul].
 rewrite !Z.shiftr_div_pow2 by lia.
 change (2^0) with 1. change (2^8) with 256.
 change (2^16) with 65536. change (2^24) with 16777216.
 rewrite Z.div_1_r.
 pose proof(xt_merge_bytes32 (Znth j I 0)) as H.
 unfold merge_int in H.
 change ((Znth j I 0) mod 4294967296=
   ((Znth j I 0) mod 256) mod 256+
   (((Znth j I 0)/256) mod 256) mod 256*256+
   (((Znth j I 0)/65536) mod 256) mod 256*65536+
   (((Znth j I 0)/16777216) mod 256) mod 256*16777216) in H.
 rewrite !Z.mod_mod in H by lia. unfold w32.
 change ((Znth j I 0) mod 256+
   256*(((Znth j I 0)/256) mod 256)+
   65536*(((Znth j I 0)/65536) mod 256)+
   16777216*(((Znth j I 0)/16777216) mod 256)=(Znth j I 0) mod 4294967296).
 lia.
Qed.
Print Assumptions xt_rvv_word_aligned.

From XtRvv Require Import RvvState.
Lemma xt_rvv_read_coordinate : forall N W H S OS PI PO vf I old r j c k,
 xt_rdomain N W H S OS PI PO vf I old ->
 0<=r -> 0<=j -> r+j<H ->
 (forall q,w32(Znth q I 0)=Znth q I 0) ->
 rv_mem_u32 I (4*(r*(S/4)+c)+j*rv_decode_ustride S+4*k)=
 Znth ((r+j)*(S/4)+c+k) I 0.
Proof.
 intros N W H S OS PI PO vf I old r j c k HD Hr Hj Hcap Hnorm.
 unfold xt_rdomain in HD. destruct HD as
 (HW & HH & HS & HSmax & HO & HOmax & Hmod & HOmod & Hso & Hsi & Hspan & Rest).
 pose proof(xt_effective_stride_row W H S j HW HH HS Hmod Hspan ltac:(lia)) as E.
 pose proof(Z.div_mod S 4 ltac:(lia)) as Hdiv.
 replace (4*(r*(S/4)+c)+j*rv_decode_ustride S+4*k)
 with (4*((r+j)*(S/4)+c+k)) by nia.
 rewrite xt_rvv_word_aligned,Hnorm. reflexivity.
Qed.

Lemma xt_rvv_component_value : forall N W H S OS PI PO vf I old nf vl r c T k j,
 xt_rdomain N W H S OS PI PO vf I old ->
 0<N -> 0<=r -> 0<=vl<=N -> r+vl<=H -> 0<=k<nf -> 0<=j<vl ->
 (forall q,w32(Znth q I 0)=Znth q I 0) ->
 Znth j (rv_vget_list N k
   (rv_ustrided_tuple nf N vl (4*(r*(S/4)+c)) S I T)) 0 =
 Znth ((r+j)*(S/4)+c+k) I 0.
Proof.
 intros. unfold rv_ustrided_tuple. rewrite xt_tuple_component_lane by lia.
 eapply xt_rvv_read_coordinate; eauto;lia.
Qed.

Lemma xt_rvv_raw_value : forall N W H S OS PI PO vf I old vl r c T j,
 xt_rdomain N W H S OS PI PO vf I old ->
 0<N -> 0<=r -> 0<=vl<=N -> r+vl<=H -> 0<=j<vl ->
 (forall q,w32(Znth q I 0)=Znth q I 0) ->
 Znth j (rv_ustrided_tuple 1 N vl (4*(r*(S/4)+c)) S I T) 0 =
 Znth ((r+j)*(S/4)+c) I 0.
Proof.
 intros N W H S OS PI PO vf I old vl r c T j HD HN Hr Hvl Hcap Hj Hnorm.
 unfold rv_ustrided_tuple. rewrite rv_strided_lane by nia.
 rewrite (Z.mod_small j N), (Z.div_small j N) by lia.
 rewrite (proj2 (Z.ltb_lt j vl)) by lia.
 replace ((r+j)*(S/4)+c) with ((r+j)*(S/4)+c+0) by ring.
 eapply xt_rvv_read_coordinate; eauto;lia.
Qed.
Print Assumptions xt_rvv_component_value.
Print Assumptions xt_rvv_raw_value.
