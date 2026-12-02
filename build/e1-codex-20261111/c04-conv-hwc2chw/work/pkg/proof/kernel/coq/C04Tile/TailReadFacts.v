(* Reads of the precise final input window. *)
From Coq Require Import ZArith List Lia Reals.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model Memory.
From C04Actual Require Import SnapshotFacts ArithmeticTactics LiteralFacts.
Local Open Scope Z_scope.
Lemma tail_image_read : forall F base n k off R j,
 0<=k -> 0<=off -> 3*k+off+4<=3*n+3 -> 0<=j<4 ->
 n_vld1q_f32_mix_rel (Z.quot(base+12*k-base) 4+off) (some_all(snapshot F base (3*n+3))) R ->
 lane j R=bits32(get F (base+4*(3*k+off+j))).
Proof.
 intros F base n k off R j HK HO HN HJ HR.
 rewrite Z.quot_div_nonneg in HR by lia;replace ((base+12*k-base)/4) with (3*k) in HR by scalar_arithmetic.
 apply (mix_snapshot_lane F base (3*n+3) (3*k+off) R j);lia||assumption.
Qed.
Lemma tail_lane_read : forall F base n idx X,
 0<=idx<3*n+3 ->
 lane 0 (n_vld1q_lane_f32 (win_get idx 1(snapshot F base (3*n+3))) X 0)=bits32(get F (base+4*idx)).
Proof.
 intros;unfold lane,n_vld1q_lane_f32;rewrite Znth_ngen by lia.
 change (bits32(Znth 0 (win_get idx 1(snapshot F base (3*n+3))) fp32_zero)=bits32(get F (base+4*idx))).
 unfold win_get;rewrite Znth_sublist by lia;replace (0+idx) with idx by lia;rewrite Znth_snapshot by lia;reflexivity.
Qed.
Lemma zero_move_lane : forall j,0<=j<4 ->lane j(n_vmovq_n_f32(fp32_of_real(0.0%R)))=0.
Proof.
 intros;unfold lane,n_vmovq_n_f32,rep;rewrite Znth_ngen by lia;rewrite literal_zero.
 change(bits32(of32 0)=0);apply bits32_of32;unfold M32;lia.
Qed.
Print Assumptions tail_image_read.
Print Assumptions tail_lane_read.
Print Assumptions zero_move_lane.
