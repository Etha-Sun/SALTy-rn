From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C28 Require Import Model Numeric.
Import ListNotations.
Local Open Scope Z_scope.
Lemma neon_load_lane : forall k X R j,
 0<=k -> k+4<=Zlength X -> 0<=j<4 ->
 n_vld1q_f32_mix_rel k (some_all X) R ->
 lane j R=bits32(Znth(k+j)X(of32 0)).
Proof.
 intros. apply ld1q_f32_mix_implies_old in H2;try lia. subst R.
 unfold lane,n_vld1q_f32,win_get;rewrite Znth_ngen by lia.
 rewrite Znth_sublist by lia. replace(j+k)with(k+j)by lia;reflexivity.
Qed.
Lemma real_lane : forall k n X Y Ar Ai Br Bi P R j,
 0<=k -> 0<=j<4 -> k+j<n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 cm_ok n X Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel (n+k) (some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel (n+k) (some_all Y) Bi ->
 n_vmulq_f32_rel Ar Br P -> n_vmlsq_f32_rel P Ai Bi R ->
 of32(lane j R)=cm_lane 0 (Znth(k+j)X(of32 0))(Znth(n+k+j)X(of32 0))
 (Znth(k+j)Y(of32 0))(Znth(n+k+j)Y(of32 0)).
Proof.
 intros k n X Y Ar Ai Br Bi P R j Hk Hj Hjn Hx Hxi Hy Hyi Hok HAr HAi HBr HBi HP HR.
 destruct Hok as [_ [_ Hok]]. specialize(Hok(k+j)ltac:(lia)).
 replace(n+(k+j))with(n+k+j)in Hok by lia.
 rewrite cm_lane_qcp by exact Hok. destruct(Z.eq_dec 0 0);[|congruence].
 repeat rewrite Forall_cons_iff in Hok. cbn in Hok.
 destruct Hok as [Ha [Hi [Hb [Hu [Hp [Hq [Hr [Hs [Ht [Hv _]]]]]]]]]].
 assert(Ep:lane j P=bits32(fp32_mul (Znth(k+j)X(of32 0))(Znth(k+j)Y(of32 0)))).
 { eapply mul_rel_lane;try eassumption;eapply neon_load_lane;try eassumption;lia. }
 rewrite (mls_rel_lane P Ai Bi R j
 (fp32_mul(Znth(k+j)X(of32 0))(Znth(k+j)Y(of32 0)))
 (Znth(n+k+j)X(of32 0))(Znth(n+k+j)Y(of32 0))) by
 (try eassumption;try (eapply neon_load_lane;try eassumption;lia)).
 apply NeonLib.of32_bits32.
Qed.
Lemma imag_lane : forall k n X Y Ar Ai Br Bi P R j,
 0<=k -> 0<=j<4 -> k+j<n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 cm_ok n X Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel (n+k) (some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel (n+k) (some_all Y) Bi ->
 n_vmulq_f32_rel Ar Bi P -> n_vmlaq_f32_rel P Ai Br R ->
 of32(lane j R)=cm_lane 1 (Znth(k+j)X(of32 0))(Znth(n+k+j)X(of32 0))
 (Znth(k+j)Y(of32 0))(Znth(n+k+j)Y(of32 0)).
Proof.
 intros k n X Y Ar Ai Br Bi P R j Hk Hj Hjn Hx Hxi Hy Hyi Hok HAr HAi HBr HBi HP HR.
 destruct Hok as [_ [_ Hok]]. specialize(Hok(k+j)ltac:(lia)).
 replace(n+(k+j))with(n+k+j)in Hok by lia.
 rewrite cm_lane_qcp by exact Hok. destruct(Z.eq_dec 1 0);[congruence|].
 repeat rewrite Forall_cons_iff in Hok. cbn in Hok.
 destruct Hok as [Ha [Hi [Hb [Hu [Hp [Hq [Hr [Hs [Ht [Hv _]]]]]]]]]].
 assert(Ep:lane j P=bits32(fp32_mul (Znth(k+j)X(of32 0))(Znth(n+k+j)Y(of32 0)))).
 { eapply mul_rel_lane;try eassumption;eapply neon_load_lane;try eassumption;lia. }
 rewrite (mla_rel_lane P Ai Br R j
 (fp32_mul(Znth(k+j)X(of32 0))(Znth(n+k+j)Y(of32 0)))
 (Znth(n+k+j)X(of32 0))(Znth(k+j)Y(of32 0))) by
 (try eassumption;try (eapply neon_load_lane;try eassumption;lia)).
 apply NeonLib.of32_bits32.
Qed.
Print Assumptions real_lane.
Print Assumptions imag_lane.

Lemma neon_real_slice : forall k l c n X Y Ar Ai Br Bi P R,
 0<=k -> 0<=l -> 0<=c -> l+c<=4 -> k+l+c<=n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y -> cm_ok n X Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel(n+k)(some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel(n+k)(some_all Y) Bi ->
 n_vmulq_f32_rel Ar Br P -> n_vmlsq_f32_rel P Ai Bi R ->
 sublist l (l+c)(n_vst1q_f32 R)=cm_piece 0 (k+l) c n X Y.
Proof.
 intros k l c n X Y Ar Ai Br Bi P R Hk Hl Hc H4 Hn HX HXi HY HYi Hok HAr HAi HBr HBi HP HR.
 assert(HL:Zlength(n_vst1q_f32 R)=4)by(unfold n_vst1q_f32;apply Zlength_ngen;lia).
 apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_sublist by lia. rewrite cm_piece_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   rewrite (real_lane k n X Y Ar Ai Br Bi P R (j+l)) by (try assumption;lia).
   unfold cm_piece;rewrite Znth_vgen by lia.
   replace(k+(j+l))with(k+l+j)by lia.
   replace(n+k+(j+l))with(n+(k+l)+j)by lia;reflexivity.
Qed.
Print Assumptions neon_real_slice.

Lemma neon_imag_slice : forall k l c n X Y Ar Ai Br Bi P R,
 0<=k -> 0<=l -> 0<=c -> l+c<=4 -> k+l+c<=n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y -> cm_ok n X Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel(n+k)(some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel(n+k)(some_all Y) Bi ->
 n_vmulq_f32_rel Ar Bi P -> n_vmlaq_f32_rel P Ai Br R ->
 sublist l (l+c)(n_vst1q_f32 R)=cm_piece 1 (k+l) c n X Y.
Proof.
 intros k l c n X Y Ar Ai Br Bi P R Hk Hl Hc H4 Hn HX HXi HY HYi Hok HAr HAi HBr HBi HP HR.
 assert(HL:Zlength(n_vst1q_f32 R)=4)by(unfold n_vst1q_f32;apply Zlength_ngen;lia).
 apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_sublist by lia. rewrite cm_piece_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   rewrite (imag_lane k n X Y Ar Ai Br Bi P R (j+l)) by (try assumption;lia).
   unfold cm_piece;rewrite Znth_vgen by lia.
   replace(k+(j+l))with(k+l+j)by lia.
   replace(n+k+(j+l))with(n+(k+l)+j)by lia;reflexivity.
Qed.
Print Assumptions neon_imag_slice.

Lemma store_low_slice : forall V, n_vst1_f32(n_vget_low_f32 V)=sublist 0 2(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V, n_vst1_lane_f32(n_vget_low_f32 V) 0=sublist 0 1(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V, n_vst1_lane_f32(n_vget_high_f32 V) 0=sublist 2 3(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_all_slice : forall V, sublist 0 4(n_vst1q_f32 V)=n_vst1q_f32 V.
Proof. reflexivity. Qed.
Lemma aligned_tail_cases : forall batch, 0<=batch<16 -> Z.rem batch 4=0 ->
 batch=0 \/ batch=4 \/ batch=8 \/ batch=12.
Proof. intros batch H Hr;pose proof(Z.quot_rem batch 4 ltac:(lia));lia. Qed.
