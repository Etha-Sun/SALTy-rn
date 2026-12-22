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
(* Each stored lane is nan_eqv (bit-identical, or both NaN) to the exact RVV lane value cm_lane. *)
Lemma real_lane : forall k n X Y Ar Ai Br Bi P R j,
 0<=k -> 0<=n -> 0<=j<4 ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel (n+k) (some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel (n+k) (some_all Y) Bi ->
 n_vmulq_f32_rel Ar Br P -> n_vmlsq_f32_rel P Ai Bi R ->
 rng (lane j R) /\
 nan_eqv (lane j R) (bits32 (cm_lane 0 (Znth(k+j)X(of32 0))(Znth(n+k+j)X(of32 0))
 (Znth(k+j)Y(of32 0))(Znth(n+k+j)Y(of32 0)))).
Proof.
 intros k n X Y Ar Ai Br Bi P R j Hk Hn Hj Hx Hxi Hy Hyi HAr HAi HBr HBi HP HR.
 pose proof (neon_load_lane k X Ar j Hk ltac:(lia) Hj HAr) as LAr.
 pose proof (neon_load_lane (n+k) X Ai j ltac:(lia) ltac:(lia) Hj HAi) as LAi.
 pose proof (neon_load_lane k Y Br j Hk ltac:(lia) Hj HBr) as LBr.
 pose proof (neon_load_lane (n+k) Y Bi j ltac:(lia) ltac:(lia) Hj HBi) as LBi.
 destruct (mul_rel_lane Ar Br P j _ _ Hj (rng_bits32 _) (rng_bits32 _) LAr LBr HP) as [RP EP].
 split.
 - eapply mls_rel_rng;[exact Hj|exact RP|apply rng_bits32|apply rng_bits32|reflexivity|exact LAi|exact LBi|exact HR].
 - rewrite cm_real_vals.
   eapply mls_rel_lane;[exact Hj|exact RP|apply rng_rv_fmul|apply rng_bits32|apply rng_bits32|reflexivity|exact LAi|exact LBi|exact EP|exact HR].
Qed.
Lemma imag_lane : forall k n X Y Ar Ai Br Bi P R j,
 0<=k -> 0<=n -> 0<=j<4 ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel (n+k) (some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel (n+k) (some_all Y) Bi ->
 n_vmulq_f32_rel Ar Bi P -> n_vmlaq_f32_rel P Ai Br R ->
 rng (lane j R) /\
 nan_eqv (lane j R) (bits32 (cm_lane 1 (Znth(k+j)X(of32 0))(Znth(n+k+j)X(of32 0))
 (Znth(k+j)Y(of32 0))(Znth(n+k+j)Y(of32 0)))).
Proof.
 intros k n X Y Ar Ai Br Bi P R j Hk Hn Hj Hx Hxi Hy Hyi HAr HAi HBr HBi HP HR.
 pose proof (neon_load_lane k X Ar j Hk ltac:(lia) Hj HAr) as LAr.
 pose proof (neon_load_lane (n+k) X Ai j ltac:(lia) ltac:(lia) Hj HAi) as LAi.
 pose proof (neon_load_lane k Y Br j Hk ltac:(lia) Hj HBr) as LBr.
 pose proof (neon_load_lane (n+k) Y Bi j ltac:(lia) ltac:(lia) Hj HBi) as LBi.
 destruct (mul_rel_lane Ar Bi P j _ _ Hj (rng_bits32 _) (rng_bits32 _) LAr LBi HP) as [RP EP].
 split.
 - eapply mla_rel_rng;[exact Hj|exact RP|apply rng_bits32|apply rng_bits32|reflexivity|exact LAi|exact LBr|exact HR].
 - rewrite cm_imag_vals.
   eapply mla_rel_lane;[exact Hj|exact RP|apply rng_rv_fmul|apply rng_bits32|apply rng_bits32|reflexivity|exact LAi|exact LBr|exact EP|exact HR].
Qed.
Print Assumptions real_lane.
Print Assumptions imag_lane.

Lemma neon_real_slice : forall k l c n X Y Ar Ai Br Bi P R,
 0<=k -> 0<=l -> 0<=c -> l+c<=4 -> k+l+c<=n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel(n+k)(some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel(n+k)(some_all Y) Bi ->
 n_vmulq_f32_rel Ar Br P -> n_vmlsq_f32_rel P Ai Bi R ->
 fp_eqv (sublist l (l+c)(n_vst1q_f32 R)) (cm_piece 0 (k+l) c n X Y).
Proof.
 intros k l c n X Y Ar Ai Br Bi P R Hk Hl Hc H4 Hn HX HXi HY HYi HAr HAi HBr HBi HP HR.
 assert(HL:Zlength(n_vst1q_f32 R)=4)by(unfold n_vst1q_f32;apply Zlength_ngen;lia).
 split.
 - rewrite Zlength_sublist by lia. rewrite cm_piece_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   destruct (real_lane k n X Y Ar Ai Br Bi P R (j+l) Hk ltac:(lia) ltac:(lia) HX HXi HY HYi HAr HAi HBr HBi HP HR) as [Rg E].
   rewrite bits32_of32_rng by exact Rg.
   unfold cm_piece;rewrite Znth_vgen by lia.
   replace(k+l+j)with(k+(j+l))by lia.
   replace(n+(k+l)+j)with(n+k+(j+l))by lia. exact E.
Qed.
Print Assumptions neon_real_slice.

Lemma neon_imag_slice : forall k l c n X Y Ar Ai Br Bi P R,
 0<=k -> 0<=l -> 0<=c -> l+c<=4 -> k+l+c<=n ->
 k+4<=Zlength X -> n+k+4<=Zlength X ->
 k+4<=Zlength Y -> n+k+4<=Zlength Y ->
 n_vld1q_f32_mix_rel k (some_all X) Ar ->
 n_vld1q_f32_mix_rel(n+k)(some_all X) Ai ->
 n_vld1q_f32_mix_rel k (some_all Y) Br ->
 n_vld1q_f32_mix_rel(n+k)(some_all Y) Bi ->
 n_vmulq_f32_rel Ar Bi P -> n_vmlaq_f32_rel P Ai Br R ->
 fp_eqv (sublist l (l+c)(n_vst1q_f32 R)) (cm_piece 1 (k+l) c n X Y).
Proof.
 intros k l c n X Y Ar Ai Br Bi P R Hk Hl Hc H4 Hn HX HXi HY HYi HAr HAi HBr HBi HP HR.
 assert(HL:Zlength(n_vst1q_f32 R)=4)by(unfold n_vst1q_f32;apply Zlength_ngen;lia).
 split.
 - rewrite Zlength_sublist by lia. rewrite cm_piece_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   destruct (imag_lane k n X Y Ar Ai Br Bi P R (j+l) Hk ltac:(lia) ltac:(lia) HX HXi HY HYi HAr HAi HBr HBi HP HR) as [Rg E].
   rewrite bits32_of32_rng by exact Rg.
   unfold cm_piece;rewrite Znth_vgen by lia.
   replace(k+l+j)with(k+(j+l))by lia.
   replace(n+(k+l)+j)with(n+k+(j+l))by lia. exact E.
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
