(* Generic list lookup lemma reused from W14 Core.v; lane semantics are the shared libraries. *)
From Coq Require Import ZArith Bool List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From ArgmaxPool Require Import EncodingOrder BitPool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma Znth_map_poly : forall {A B : Type} (f : A -> B) (L : list A) j (d : B) (d' : A),
  0 <= j < Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
  intros A B f L j d d' H. unfold Znth.
  assert (Hn : (Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H; lia).
  rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map; assumption).
  rewrite map_nth. reflexivity.
Qed.


Lemma length_zseq : forall n z,length (Zseq z n)=n.
Proof. intros n z;apply Zseq_length. Qed.
Lemma nth_zseq : forall n z k d,(k<n)%nat -> nth k (Zseq z n) d=z+Z.of_nat k.
Proof.
 induction n;intros z k d H;[lia|]. destruct k;cbn [Zseq nth];[lia|].
 rewrite IHn by lia. rewrite Nat2Z.inj_succ;lia.
Qed.
Lemma nth_zgen : forall A (f:Z->A) first count j d,
 0<=j<count -> Znth j (map f (Zseq first (Z.to_nat count))) d = f(first+j).
Proof.
 intros A f first count j d H.
 rewrite Znth_map_poly with (d':=0) by (rewrite Zlength_correct,length_zseq;lia).
 unfold Znth. rewrite nth_zseq by lia. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma length_rvv_vgen : forall A vl (f:Z->A),0<=vl->Zlength(R.vgen vl f)=vl.
Proof. intros;unfold R.vgen;rewrite Zlength_correct,length_map,length_zseq;lia. Qed.
Lemma nth_rvv_vgen : forall vl f j,0<=j<vl->N.lane j (R.vgen vl f)=f j.
Proof. intros;unfold N.lane,R.vgen;rewrite nth_zgen by assumption;f_equal;lia. Qed.
Lemma lane_app_prefix : forall X T n j,Zlength X=n->0<=j<n->N.lane j (X++T)=N.lane j X.
Proof.
 intros X T n j HX Hj;unfold N.lane,Znth. apply app_nth1. rewrite Zlength_correct in HX;lia.
Qed.
Lemma rvv_gt_lane : forall vl X V j,0<=j<vl->
 N.lane j (R.rv_vmfgt_vv_list vl X V)=R.rv_fgt (N.lane j X) (N.lane j V).
Proof. intros;unfold R.rv_vmfgt_vv_list,R.vmap2;rewrite nth_rvv_vgen by assumption;reflexivity. Qed.
Lemma rvv_merge_lane : forall vl V X M j,0<=j<vl->
 N.lane j (R.rv_vmerge_vvm_list vl V X M)=
 if N.lane j M =? 0 then N.lane j V else N.lane j X.
Proof. intros;unfold R.rv_vmerge_vvm_list,R.vmap3;rewrite nth_rvv_vgen by assumption;reflexivity. Qed.
Lemma rvv_index_lane : forall vl I x M j,0<=j<vl->
 N.lane j (R.rv_vmerge_vxm_list vl I x M)=
 if N.lane j M =? 0 then N.lane j I else R.u32 x.
Proof. intros;unfold R.rv_vmerge_vxm_list,R.vmap2;rewrite nth_rvv_vgen by assumption;reflexivity. Qed.
Definition rvv_update_lists vl V I X x M :=
 (R.rv_vmerge_vvm_list vl V X M,R.rv_vmerge_vxm_list vl I x M).
Theorem rvv_update_lane : forall vl V I X x T j,
 0<=j<vl -> 0<=N.lane j V<4294967296 ->0<=N.lane j X<4294967296 ->
 let M:=R.rv_vmfgt_vv_list vl X V++T in
 (N.lane j (fst (rvv_update_lists vl V I X x M)),N.lane j (snd (rvv_update_lists vl V I X x M)))=
 bit_step (N.lane j V,N.lane j I) (N.lane j X,x).
Proof.
 intros vl V I X x T j Hj HV HX;cbv zeta.
 unfold rvv_update_lists;cbn [fst snd]. rewrite rvv_merge_lane,rvv_index_lane by assumption.
 rewrite lane_app_prefix with (n:=vl) by (try assumption;apply length_rvv_vgen;lia).
 rewrite rvv_gt_lane by assumption.
 change (rvv_bit_step (N.lane j V,N.lane j I) (N.lane j X,x)=bit_step (N.lane j V,N.lane j I) (N.lane j X,x)).
 apply rvv_bit_step_correct;assumption.
Qed.
Theorem neon_update_lane : forall V I X J j,
 0<=j<4 ->cell_valid(N.lane j V,N.lane j I)->0<=N.lane j X<4294967296 ->0<=N.lane j J<4294967296 ->
 (N.lane j (N.n_vbslq_f32 (N.n_vcgtq_f32 X V) X V),
  N.lane j (N.n_vbslq_u32 (N.n_vcgtq_f32 X V) J I)) =
 neon_bit_step (N.lane j V,N.lane j I) (N.lane j X,N.lane j J).
Proof.
 intros V I X J j Hj HV HX HJ.
 unfold N.n_vbslq_f32,N.n_vbslq_u32,N.n_vcgtq_f32,N.map3,N.map2,N.lane.
 rewrite !Znth_ngen by lia.
 unfold neon_bit_step;cbn [fst snd].
 unfold N.lane in HJ. unfold R.u32. rewrite Z.mod_small by assumption. reflexivity.
Qed.
