From Coq Require Import ZArith List Bool Lia.
From SimpleC.SL Require Import FloatLib.
From AUXLib Require Import ListLib.
From QC4W Require Import NibbleModel.
Require Import PackedModel VektoRvv.RvvModel ClampExamples ClampBridge PipelineBridge.
Local Open Scope Z_scope.
Definition lane_convert K p zp j A :=
 rv_fcvt_f_x (rv_sra32 (acc_prefix (rounded_depth K) p zp j A) 4).
Definition lane_multiply K p zp j A inv := rv_fmul (lane_convert K p zp j A) (bits32 inv).
Definition lane_preclamp K p zp j A inv :=
 rv_ffma (lane_multiply K p zp j A inv)
 (bits32 (Znth j (scales p) (of32 0))) (bits32 (Znth j (biases p) (of32 0))).
(* No comparison of A/B outputs is part of this premise. Each conjunct is a
   boolean classification of an input or a named original arithmetic stage.
   Includes all 16 lanes of each loaded panel, including padding lanes. *)
Definition lane_trace_ok K p zp j A inv :=
 negb(isnan32(bits32(Znth j (scales p) (of32 0)))) &&
 negb(isnan32(bits32(Znth j (biases p) (of32 0)))) &&
 negb(isnan32(lane_convert K p zp j A)) &&
 negb(isnan32(lane_multiply K p zp j A inv)) &&
 negb(isnan32(lane_preclamp K p zp j A inv)).
Definition c017b_check K zp A Ps inv lo hi : bool :=
 negb(isnan32(bits32 inv)) && negb(isnan32(bits32 lo)) && negb(isnan32(bits32 hi)) &&
 forallb (fun tile=>forallb (fun j=>lane_trace_ok K (panel_at Ps (Z.of_nat tile)) zp (Z.of_nat j) A inv)
 (seq 0 16)) (seq 0 (length Ps)).
Definition c017b K zp A Ps inv lo hi : Prop :=c017b_check K zp A Ps inv lo hi=true.
Lemma c017b_lane : forall K zp A Ps inv lo hi tile j,
 c017b K zp A Ps inv lo hi ->0<=tile<Zlength Ps ->0<=j<16 ->
 isnan32(bits32 lo)=false /\ isnan32(bits32 hi)=false /\
 isnan32(lane_preclamp K (panel_at Ps tile) zp j A inv)=false.
Proof.
 intros K zp A Ps inv lo hi tile j H Ht Hj.
 unfold c017b,c017b_check in H.
 repeat rewrite andb_true_iff in H.
 destruct H as [[[_ Nl] Nh] H].
 apply forallb_forall with (x:=Z.to_nat tile) in H.
 2: { apply in_seq;rewrite Zlength_correct in Ht;lia. }
 apply forallb_forall with (x:=Z.to_nat j) in H.
 2: { apply in_seq;lia. }
 rewrite !Z2Nat.id in H by lia.
 unfold lane_trace_ok in H;repeat rewrite andb_true_iff in H.
 destruct H as [[[[_ _] _] _] Nf].
 apply negb_true_iff in Nl,Nh,Nf;tauto.
Qed.
Lemma c017b_clamp : forall K zp A Ps inv lo hi tile j,
 c017b K zp A Ps inv lo hi ->0<=tile<Zlength Ps ->0<=j<16 ->
 fixed_clamp (lane_preclamp K (panel_at Ps tile) zp j A inv) (bits32 lo) (bits32 hi)=
 rv_fmin (rv_fmax (lane_preclamp K (panel_at Ps tile) zp j A inv) (bits32 lo)) (bits32 hi).
Proof.
 intros K zp A Ps inv lo hi tile j H Ht Hj.
 destruct(c017b_lane K zp A Ps inv lo hi tile j H Ht Hj) as [Nl [Nh Nf]].
 apply fixed_clamp_numbers;try assumption.
 rewrite ne_self_nan by (unfold lane_preclamp,rv_ffma;apply bits32_range).
 rewrite Nf;reflexivity.
Qed.
Print Assumptions c017b_clamp.
