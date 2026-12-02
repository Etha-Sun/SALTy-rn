From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export SourceFacts.
Local Open Scope Z_scope.
Lemma dw_span_nat_length : forall n F p,Zlength(dw_span_nat F p n)=Z.of_nat n.
Proof. induction n;intros;cbn[dw_span_nat];[reflexivity|rewrite Zlength_cons,IHn;lia]. Qed.
Lemma dw_span_length : forall F p n,0<=n ->Zlength(dw_span F p n)=n.
Proof. intros;unfold dw_span;rewrite dw_span_nat_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma dw_span_nat_lane : forall n F p j d,0<=j<Z.of_nat n ->
 Znth j(dw_span_nat F p n)d=dw_get F(p+4*j).
Proof.
 induction n as[|n IH];intros F p j d Hj;[cbn in Hj;lia|].
 cbn[dw_span_nat]. destruct(Z.eq_dec j 0)as[->|Hne].
 - rewrite Znth0_cons. f_equal;lia.
 - rewrite Znth_cons by lia. rewrite IH by lia. f_equal;lia.
Qed.
Lemma dw_span_lane : forall F p n j d,0<=j<n ->
 Znth j(dw_span F p n)d=dw_get F(p+4*j).
Proof. intros. unfold dw_span. apply dw_span_nat_lane. rewrite Z2Nat.id by lia;assumption. Qed.
Lemma dw_neon_load_lane : forall F p j,0<=j<4 ->
 lane j(n_vld1q_f32(win_get 0 4(dw_span F p 4)))=bits_of_fp32(dw_get F(p+4*j)).
Proof.
 intros F p j Hj. unfold lane,n_vld1q_f32.
 rewrite Znth_ngen by lia. unfold win_get. rewrite Znth_sublist0 by lia.
 rewrite dw_span_lane by lia. reflexivity.
Qed.
Lemma dw_rvv_load_length : forall F p n,0<=n ->Zlength(dw_vload F p n)=n.
Proof. intros;unfold dw_vload;apply Zlength_vle_f32;assumption. Qed.
Lemma dw_rvv_load_lane : forall F p n T j,0<=j<n ->
 Znth j(app(dw_vload F p n)T)0=bits_of_fp32(dw_get F(p+4*j)).
Proof.
 intros F p n T j Hj. rewrite Znth_app_l by(rewrite dw_rvv_load_length by lia;assumption).
 unfold dw_vload,rv_vle_f32_list. rewrite Znth_vgen by lia.
 rewrite Znth_sublist0 by lia. rewrite dw_span_lane by lia. reflexivity.
Qed.
Print Assumptions dw_neon_load_lane.
Print Assumptions dw_rvv_load_lane.
